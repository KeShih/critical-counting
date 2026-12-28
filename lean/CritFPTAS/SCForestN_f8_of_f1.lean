import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [F8] `f8_of_f1` (obligation `scforest`; deterministic given the hypotheses)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean` (v2), theorem
`CritFPTAS.SCForest.f8_of_f1 {d : ℕ} (hd : 2 ≤ d) (hF1 : F1Stmt d) : F8Stmt d`. Proved here as
`CritFPTAS.SCForest.N.f8_of_f1` (node-file convention, report §11.2: the frozen binders and
conclusion verbatim, then one hypothesis per `may_assume` entry, copied from `PlanSigs.lean`), and
restated as `CritFPTAS.SCForest.f8_of_f1_proof` with the same type.

`may_assume` hypotheses (all four of the plan, each a frozen node statement of `SCForestNodes.lean`
as a proposition of `SCForestDefsNodes.lean`; the final assembly discharges them):
* `H_same_charged : SameStmt d` ([F-SAME] `same_charged`);
* `H_short_charged : ShortStmt d` ([F-SHORT] `short_charged`, used at `K = 1`);
* `H_depth0_charged : Depth0Stmt d` ([DEPTH0] `depth0_charged`);
* `H_ext_full : ExtFullStmt d` ([EXT-FULL] `ext_full`; parts (1), (2), (4), (5)).

Source (forest.md §3): "Estimate (F1) implies (F8). In fact all chords of depth at most `h+2` cost at
most `C(h+3)Z`. … These arguments include chords at depth zero. All other pairs at distance at most
`h` have a witnessing connector outside the spine, where depths differ from the exterior convention by
one. This proves the reduction, increasing `A` to at least one."

## Proof (the result holds with `A = 1`)

Fix a bare-live prefix with path `l`, `vs = V(l)`, `H = G[S] − vs`, `X = N(vs) ∖ vs`, a full
breadth-first forest `par` of `G[S]` from `vs`, and `h ≥ 1`. The exterior datum is
`(parE, asg) = (fullToExt X par, asgOfFull par)`, admissible by EXT-FULL (4). Deterministically
(`f8_of_f1_det`):

  `fullW h ≤ depth0Count + lowW_H(parE, h) + crowdW_H(parE, h)`.

* A crowded full chord of full depth `0` counts at most `1` in `depth0Count`.
* A full chord `e` of full depth `r_G(e) ≥ 1` has both endpoints off `vs`, so it is an exterior chord
  of `parE` (EXT-FULL (5); `par` and `parE` agree off `X`), with `r_G(e) = r_H(e) + 1`
  (EXT-FULL (1), (2)); its weight `d^{-2 r_G(e)}` is at most `d^{-2 r_H(e)}`.
  - If `r_H(e) ≤ h`, it is a term of `lowW_H(parE, h)`.
  - Otherwise `r_G(e) ≥ h + 2`. Its witnessing `G[S]`-connector `p` (length `≤ h`) starts at an
    endpoint of full depth `≥ h + 2`; full depth is `1`-Lipschitz along edges (`f8_of_f1_depth_adj`),
    so every vertex of `p` has full depth `≥ 2`, hence lies off `vs`, and `p` is an `H`-walk of the
    same length (`f8_of_f1_walk`). The other chord `f` has an endpoint of full depth `≥ 2`, so both its
    endpoints have full depth `≥ 1` and `f` is an exterior chord (`f8_of_f1_far_edge`, EXT-FULL (5)).
    Hence `e` is crowded in `H` at scale `h`: a term of `crowdW_H(parE, h)`.

Charges (`f8_of_f1`): `lowQ` is charged with weight `h + 1` from `H_same_charged` + `H_short_charged 1`
+ `lowW_le_split` (`f8_of_f1_low`, the proof of the template's `low_charged`); `crowdQ` is charged with
weight `h` (`hF1`); both are read at the exterior datum of the full forest (`f8_of_f1_pull`, through
EXT-FULL (4)); `depth0Q` is charged with weight `1`. All three weights are at most `(h + 1)^1`
(`charged_wt`), and `charged_add` + `charged_mono` with `f8_of_f1_det` conclude.

## Reuse

`charged_add`, `charged_wt`, `charged_mono`, `lowW_le_split` (SC-FOREST API, `SCForestCharge` /
`SCForestDefsNodes`); the definitions `fullW`, `depth0Count`, `lowW`, `crowdW`, `fullToExt`,
`asgOfFull`, `fullWQ`, `depth0Q`, `lowQ`, `crowdQ`; the depth bookkeeping pattern of
`SCForestCharge.exists_parent` and `SCForestN_ext_full` (`Nat.sInf_mem`, `Nat.sInf_le`); Mathlib
`Walk.cons`, `Walk.length_cons`, `Adj.reachable`, `Reachable.trans`, `Sym2.ind`, `Sym2.mem_iff`,
`SimpleGraph.mem_edgeSet`, `Finset.sum_filter_add_sum_filter_not`, `Finset.sum_filter`,
`Finset.sum_add_distrib`, `Finset.sum_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`Finset.card_eq_sum_ones`, `pow_le_pow_of_le_one`, `pow_le_one₀`, `inv_le_one_of_one_le₀`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## Depth bookkeeping for a graph and a root set -/

section gen

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (vs : Finset V)

/-- A rooted vertex has a walk to the root set whose length is its depth. -/
lemma f8_of_f1_depth_spec {x : V} (hx : Rooted G vs x) :
    ∃ i ∈ vs, ∃ p : G.Walk x i, p.length = depth G vs x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ vs, ∃ p : G.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

/-- Vertices of the root set have depth zero. -/
lemma f8_of_f1_depth_of_mem {x : V} (hx : x ∈ vs) : depth G vs x = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩)

/-- Positive depth means off the root set. -/
lemma f8_of_f1_not_mem {x : V} (hx : 1 ≤ depth G vs x) : x ∉ vs := fun h => by
  rw [f8_of_f1_depth_of_mem G vs h] at hx
  omega

/-- A neighbour of a rooted vertex is rooted. -/
lemma f8_of_f1_rooted_adj {x y : V} (h : G.Adj x y) (hy : Rooted G vs y) : Rooted G vs x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

/-- Depth is `1`-Lipschitz along edges: `r(x) ≤ r(y) + 1` for an edge `xy` with `y` rooted. -/
lemma f8_of_f1_depth_adj {x y : V} (h : G.Adj x y) (hy : Rooted G vs y) :
    depth G vs x ≤ depth G vs y + 1 := by
  obtain ⟨i, hi, q, hq⟩ := f8_of_f1_depth_spec G vs hy
  exact Nat.sInf_le ⟨i, hi, Walk.cons h q, by rw [Walk.length_cons, hq]⟩

/-- The depth of an edge is at most the depth of each endpoint. -/
lemma f8_of_f1_edgeDepth_le {e : Sym2 V} {x : V} (hx : x ∈ e) :
    edgeDepth G vs e ≤ depth G vs x := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- An edge with rooted endpoints, one of depth at least `2`, has both endpoints off the root set. -/
lemma f8_of_f1_far_edge {f : Sym2 V} (hfG : f ∈ G.edgeSet) (hroot : ∀ x ∈ f, Rooted G vs x)
    {b : V} (hb : b ∈ f) (hdb : 2 ≤ depth G vs b) : ∀ z ∈ f, z ∉ vs := by
  induction f using Sym2.ind with
  | _ u v =>
    intro z hz
    have hadj : G.Adj u v := (SimpleGraph.mem_edgeSet G).1 hfG
    have e1 := f8_of_f1_depth_adj G vs hadj (hroot v (Sym2.mem_mk_right u v))
    have e2 := f8_of_f1_depth_adj G vs hadj.symm (hroot u (Sym2.mem_mk_left u v))
    apply f8_of_f1_not_mem G vs
    rcases Sym2.mem_iff.1 hz with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl <;> omega

/-- A chord of a full tree is an edge with rooted endpoints. -/
lemma f8_of_f1_chord {l : List V} {par : V → Option V} {e : Sym2 V}
    (he : e ∈ fullChords G l par) : e ∈ G.edgeSet ∧ ∀ x ∈ e, Rooted G l.toFinset x := by
  simp only [fullChords, chords, Finset.mem_filter, Finset.mem_univ, true_and, IsChord] at he
  exact ⟨he.1.1, he.1.2.1⟩

end gen

/-! ## Deep connectors are exterior walks -/

section ext

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)

/-- An edge of `G[S]` with both endpoints off `V(l)` is an edge of `H`. -/
lemma f8_of_f1_adj {x y : V} (h : P.GS.Adj x y) (hx : x ∉ l.toFinset) (hy : y ∉ l.toFinset) :
    (exH P l).Adj x y :=
  (show P.GS.Adj x y ∧ x ∉ l.toFinset ∧ y ∉ l.toFinset from ⟨h, hx, hy⟩)

/-- **Deep walks avoid the spine.** A `G[S]`-walk from a rooted vertex whose full depth exceeds the
walk's length is a walk of `H = G[S] − V(l)` of the same length, and the full depth drops by at most
the length along it. -/
lemma f8_of_f1_walk : ∀ {a b : V} (p : P.GS.Walk a b), Rooted P.GS l.toFinset a →
    p.length + 1 ≤ depth P.GS l.toFinset a →
    ∃ q : (exH P l).Walk a b, q.length = p.length ∧
      depth P.GS l.toFinset a ≤ depth P.GS l.toFinset b + p.length := by
  intro a b p
  induction p with
  | nil => intro _ _; exact ⟨Walk.nil, rfl, by simp⟩
  | @cons a c b hac p ih =>
    intro ha hlen
    rw [Walk.length_cons] at hlen ⊢
    have hc : Rooted P.GS l.toFinset c := f8_of_f1_rooted_adj P.GS _ hac.symm ha
    have h1 := f8_of_f1_depth_adj P.GS _ hac hc
    obtain ⟨q, hq, hdep⟩ := ih hc (by omega)
    have hav : a ∉ l.toFinset := f8_of_f1_not_mem P.GS _ (by omega)
    have hcv : c ∉ l.toFinset := f8_of_f1_not_mem P.GS _ (by omega)
    exact ⟨Walk.cons (f8_of_f1_adj P l hac hav hcv) q, by rw [Walk.length_cons, hq], by omega⟩

open Classical in
/-- **The deterministic step of [F8].** For a full breadth-first forest `par` at the path `l` and
the exterior forest `parE = fullToExt X par`:
`W_h(t) ≤ #(depth-zero chords) + Σ_{r_e ≤ h} d^{-2 r_e} + W_h(parE)`. -/
theorem f8_of_f1_det (hd : 1 ≤ d) (H_ext_full : ExtFullStmt d) {par : V → Option V}
    (hpar : IsBFSForest P.GS l.toFinset par) (h : ℕ) :
    fullW P.GS d l par h ≤ depth0Count P.GS l par +
      lowW (exH P l) (exX P l) d (fullToExt (exX P l) par) h +
      crowdW (exH P l) (exX P l) d (fullToExt (exX P l) par) h := by
  obtain ⟨h1, h2, -, h4, h5⟩ := H_ext_full P l
  have hE : IsBFSForest (exH P l) (exX P l) (fullToExt (exX P l) par) := (h4 par hpar).1
  have hag : ∀ x, x ∉ exX P l → par x = fullToExt (exX P l) par x := fun x hx => by
    simp only [fullToExt, if_neg hx]
  have hch := h5 par _ hpar hE hag
  have hx0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hx1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  -- a full chord of positive depth has both endpoints off the spine
  have hoff : ∀ e ∈ fullChords P.GS l par, ¬ edgeDepth P.GS l.toFinset e = 0 →
      ∀ x ∈ e, x ∉ l.toFinset := fun e _ hr x hx =>
    f8_of_f1_not_mem P.GS _ (by have := f8_of_f1_edgeDepth_le P.GS l.toFinset hx; omega)
  -- on such chords the full depth is the exterior depth plus one
  have hdep : ∀ e ∈ fullChords P.GS l par, (∀ x ∈ e, x ∉ l.toFinset) →
      edgeDepth P.GS l.toFinset e = edgeDepth (exH P l) (exX P l) e + 1 := by
    intro e he hoffe
    have hroot := (f8_of_f1_chord P.GS he).2
    induction e using Sym2.ind with
    | _ x y =>
      have hx := hoffe x (Sym2.mem_mk_left x y)
      have hy := hoffe y (Sym2.mem_mk_right x y)
      have ex := h2 x hx ((h1 x hx).2 (hroot x (Sym2.mem_mk_left x y)))
      have ey := h2 y hy ((h1 y hy).2 (hroot y (Sym2.mem_mk_right x y)))
      simp only [edgeDepth, Sym2.lift_mk]
      omega
  -- a crowded full chord of full depth `≥ h + 2` is crowded in `H`
  have hcr : ∀ e ∈ fullChords P.GS l par,
      (∃ f ∈ fullChords P.GS l par, f ≠ e ∧ EdgeNear P.GS h e f) →
      h + 2 ≤ edgeDepth P.GS l.toFinset e →
      Crowded (exH P l) (exX P l) (fullToExt (exX P l) par) h e := by
    rintro e he ⟨f, hf, hfe, a, ha, b, hb, p, hp⟩ hr
    have hra := (f8_of_f1_chord P.GS he).2 a ha
    have hda := f8_of_f1_edgeDepth_le P.GS l.toFinset ha
    obtain ⟨q, hq, hdq⟩ := f8_of_f1_walk P l p hra (by omega)
    obtain ⟨hfG, hfroot⟩ := f8_of_f1_chord P.GS hf
    have hoff_f := f8_of_f1_far_edge P.GS l.toFinset hfG hfroot hb (by omega)
    exact ⟨f, (hch f).2 ⟨hf, hoff_f⟩, hfe, a, ha, b, hb, q, by omega⟩
  -- the depth-zero part
  have hA : ∑ e ∈ (fullChords P.GS l par).filter (fun e => edgeDepth P.GS l.toFinset e = 0),
      (if ∃ f ∈ fullChords P.GS l par, f ≠ e ∧ EdgeNear P.GS h e f then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth P.GS l.toFinset e) else 0) ≤ depth0Count P.GS l par := by
    unfold depth0Count
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs
    · rw [Nat.cast_one]; exact pow_le_one₀ hx0 hx1
    · norm_num
  -- the positive-depth part
  have hB : ∑ e ∈ (fullChords P.GS l par).filter (fun e => ¬ edgeDepth P.GS l.toFinset e = 0),
      (if ∃ f ∈ fullChords P.GS l par, f ≠ e ∧ EdgeNear P.GS h e f then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth P.GS l.toFinset e) else 0) ≤
      lowW (exH P l) (exX P l) d (fullToExt (exX P l) par) h +
        crowdW (exH P l) (exX P l) d (fullToExt (exX P l) par) h := by
    unfold lowW crowdW
    rw [Finset.sum_filter (fun e => edgeDepth (exH P l) (exX P l) e ≤ h), ← Finset.sum_add_distrib]
    calc _ ≤ ∑ e ∈ (fullChords P.GS l par).filter (fun e => ¬ edgeDepth P.GS l.toFinset e = 0),
          ((if edgeDepth (exH P l) (exX P l) e ≤ h then
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) else 0) +
            (if Crowded (exH P l) (exX P l) (fullToExt (exX P l) par) h e then
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) else 0)) := by
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨he', hr⟩ := Finset.mem_filter.1 he
          have hoffe := hoff e he' hr
          have hde := hdep e he' hoffe
          have hw : ((d : ℝ)⁻¹) ^ (2 * edgeDepth P.GS l.toFinset e) ≤
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) :=
            pow_le_pow_of_le_one hx0 hx1 (by omega)
          have hw0 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) := by positivity
          by_cases hc : ∃ f ∈ fullChords P.GS l par, f ≠ e ∧ EdgeNear P.GS h e f
          · rw [if_pos hc]
            by_cases hl : edgeDepth (exH P l) (exX P l) e ≤ h
            · rw [if_pos hl]
              have : (0 : ℝ) ≤ (if Crowded (exH P l) (exX P l) (fullToExt (exX P l) par) h e then
                  ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) else 0) := by
                split_ifs <;> linarith
              linarith
            · rw [if_neg hl, if_pos (hcr e he' hc (by omega))]
              linarith
          · rw [if_neg hc]
            split_ifs <;> linarith
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => ?_)
          · obtain ⟨he', hr⟩ := Finset.mem_filter.1 he
            exact (hch e).2 ⟨he', hoff e he' hr⟩
          · have hw0 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) := by
              positivity
            split_ifs <;> linarith
  unfold fullW
  rw [← Finset.sum_filter_add_sum_filter_not (fullChords P.GS l par)
    (fun e => edgeDepth P.GS l.toFinset e = 0)]
  linarith

end ext

/-! ## Charges -/

/-- **Low chords** (the proof of the template's `low_charged`, from the hypotheses): `lowQ` is
charged with weight `h + 1`, by `lowW_le_split` from [F-SAME] and [F-SHORT] at `K = 1`. -/
theorem f8_of_f1_low {d : ℕ} (H_same_charged : SameStmt d) (H_short_charged : ShortStmt d) :
    Charged d (extAdm d) (fun h => (h : ℝ) + 1) (lowQ d) := by
  have hwt : ∀ h : ℕ, 1 ≤ h → (0 : ℝ) ≤ (h : ℝ) + 1 := fun h _ => by positivity
  have hS : Charged d (extAdm d) (fun h => (h : ℝ) + 1) (sameQ d) :=
    charged_wt (K := 1) zero_le_one (fun h _ => by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith) H_same_charged
  refine charged_mono ?_ (charged_add hwt hS (H_short_charged 1))
  intro V _ _ P l a _ h _
  exact lowW_le_split (exH P l) (exX P l) d a.1 a.2 h

/-- **Pullback to full trees.** An exterior-charged quantity, read at the exterior datum
`(fullToExt X par, asgOfFull par)` of a full forest `par`, is charged on full trees with the same
constants (admissibility by EXT-FULL (4)). -/
theorem f8_of_f1_pull {d : ℕ} (H_ext_full : ExtFullStmt d) {wt : ℕ → ℝ} {Q : PQ d ExtData}
    (hQ : Charged d (extAdm d) wt Q) :
    Charged d (fullAdm d) wt (fun V _ _ P l par h =>
      Q V P l (fullToExt (exX P l) par, asgOfFull par) h) := by
  obtain ⟨c, C₁, C₂, hc, hC₂, H⟩ := hQ
  refine ⟨c, C₁, C₂, hc, hC₂, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  exact ⟨Z, hZ, fun w t ht hl par hpar h hh =>
    B w t ht hl (fullToExt (exX P _) par, asgOfFull par) ((H_ext_full P _).2.2.2.1 par hpar) h hh⟩

/-- **[F8] (F1) implies (F8)** (forest.md §3): "Estimate (F1) implies (F8). In fact all chords of
depth at most `h+2` cost at most `C(h+3)Z`. Follow the two descending arms to the spine. If these
reach different pivots, start at the later one and take the route to the earlier pivot. This gives
a first failure at lag `2r+1` or `2r+2` … If the arms reach the same pivot but first meet at depth
`a`, … the weighted first-repeat forecasts of §1 pay the cost. … These arguments include chords at
depth zero. All other pairs at distance at most `h` have a witnessing connector outside the spine,
where depths differ from the exterior convention by one. This proves the reduction, increasing `A`
to at least one." Node-file form (report §11.2): the frozen statement with the `may_assume`
hypotheses. Proved with `A = 1`. -/
theorem f8_of_f1 {d : ℕ} (hd : 2 ≤ d) (hF1 : F1Stmt d) (H_same_charged : SameStmt d)
    (H_short_charged : ShortStmt d) (H_depth0_charged : Depth0Stmt d)
    (H_ext_full : ExtFullStmt d) : F8Stmt d := by
  refine ⟨1, ?_⟩
  have hwt : ∀ h : ℕ, 1 ≤ h → (0 : ℝ) ≤ ((h : ℝ) + 1) ^ 1 := fun h _ => by positivity
  have hD : Charged d (fullAdm d) (fun h => ((h : ℝ) + 1) ^ 1) (depth0Q d) :=
    charged_wt (K := 1) zero_le_one (fun h _ => by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      rw [one_mul, pow_one]; linarith) H_depth0_charged
  have hL := charged_wt (K := 1) (wt₂ := fun h => ((h : ℝ) + 1) ^ 1) zero_le_one
    (fun h _ => by rw [one_mul, pow_one]) (f8_of_f1_pull H_ext_full (f8_of_f1_low H_same_charged
      H_short_charged))
  have hF := charged_wt (K := 1) (wt₂ := fun h => ((h : ℝ) + 1) ^ 1) zero_le_one
    (fun h _ => by rw [one_mul, pow_one]; linarith) (f8_of_f1_pull H_ext_full hF1)
  refine charged_mono ?_ (charged_add hwt (charged_add hwt hD hL) hF)
  intro V _ _ P l par hpar h _
  exact f8_of_f1_det P l (by omega) H_ext_full hpar h

end N

/-- **[F8]** restated under the name of the task (`f8_of_f1_proof`, like `condE_path_proof`,
`rev_charge_proof` and `ext_full_proof`): the frozen statement of `f8_of_f1` with the four
`may_assume` hypotheses, type identical to `N.f8_of_f1`. -/
theorem f8_of_f1_proof {d : ℕ} (hd : 2 ≤ d) (hF1 : F1Stmt d) (H_same_charged : SameStmt d)
    (H_short_charged : ShortStmt d) (H_depth0_charged : Depth0Stmt d)
    (H_ext_full : ExtFullStmt d) : F8Stmt d :=
  N.f8_of_f1 hd hF1 H_same_charged H_short_charged H_depth0_charged H_ext_full

end SCForest
end CritFPTAS
