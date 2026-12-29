import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [GEO-SPACE] `geo_space`: proof (the frozen type `GeoSpaceStmt`)

Source (arms.md:16): "Points within that distance of one surviving chord have bounded total number by
bounded degree. Points near different surviving chords are separated by `L` minus twice the cutoff,
since surviving chords are separated already in `H`"; arms.md:102: "In a segment of length `s` at most
`C_ρ+ρs` sites are within a prescribed fixed radius of such endpoints, by the spacing argument of §1".

Frozen statement: `GeoSpaceStmt` (`SCArmsDefsPlan.lean:211`, sha256 of the module
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`). No hypotheses (`may_assume = []`).

## Proof

1. **The arm is an `H`-geodesic** (`geo_space_edist_arm`): for `j ≤ k ≤ r(x)`,
   `edist_H(armAt x j, armAt x k) = k − j`. Upper bound: consecutive arm vertices are adjacent
   (`geo_space_arm_adj`). Lower bound: `r` is the distance to `X`, so `r(u) ≤ |p| + r(v)` for every walk
   `p : u → v` (`geo_space_depth_le_walk_add`), and `r(armAt x k) = r(x) − k` (`geo_space_arm_spec`).
   For an unrooted `x`, `r(x) = 0` and only `j = k = 0` occurs.
2. **Near one chord** (`F2`): if positions `k ≤ k'` are both within `R₀` of an endpoint of the same
   chord `e` (an `H`-edge, so its endpoints are at distance `≤ 1`), then `k' − k ≤ 2R₀ + 1`.
3. **Near two chords** (`F3`): if `k ≤ k'` are within `R₀` of endpoints of distinct chords `e ≠ f`, with
   `e` not crowded at scale `L`, then `k' − k > L − 2R₀` (otherwise the endpoints are joined by a walk of
   length `≤ L`, i.e. `EdgeNear H L e f`, and `e` is crowded).
4. **Counting** (part (i)): every near position `k` lies on a non-crowded chord (`F1`, from
   `Z ⊆ ncEnds`). The *leaders* `T` (the first near position of each chord) are pairwise more than
   `L − 2R₀` apart (`F3`), so `|T|·(L−2R₀) ≤ (k₁−k₀) + (L−2R₀)` (disjoint intervals `[t, t+L−2R₀)` inside
   `[k₀, k₁+L−2R₀)`); every near position is within `2R₀+1` after its chord's leader (`F2`), so the near
   set has at most `(2R₀+2)|T| ≤ (4R₀+2)(1 + (k₁−k₀)/(L−2R₀))` elements.
5. **Exponential form** (part (ii)): `R₀ = ⌈2A/(δρ)⌉` gives `A e^{−δ(R₀+1)} ≤ ρ/2`;
   `L₀ = 2R₀ + 1 + ⌈2A(4R₀+2)/ρ⌉` gives `A(4R₀+2)/(L−2R₀) ≤ ρ/2`; `C = A(4R₀+2) + ρ/2`. Split the sum
   into near positions (weight `≤ A`, counted by (i)) and far ones (weight `≤ ρ/2` each).

Reused (copied, not imported, per the plan §11.4 hint): the depth/arm patterns
`SCForest.N.fd_depth_spec`, `fd_depth_le_walk`, `fd_depth_mem`, `fd_rooted_of_adj`
(`SCForestForeDefs.lean`) and `arm_spec`, `arm_step` (`SCForestCoreBase.lean`), renamed with the
prefix `geo_space_`. Mathlib: `SimpleGraph.edist_triangle`, `edist_comm`, `edist_le_one_iff_adj_or_eq`,
`edist_eq_one_iff_adj`, `exists_walk_of_edist_ne_top`, `Finset.inf_le_iff`, `Finset.card_biUnion`,
`Finset.card_biUnion_le`, `Nat.card_Icc`, `Nat.card_Ico`, `Sym2.mem_and_mem_iff`,
`Real.add_one_le_exp`, `Nat.le_ceil`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock

/-! ## 1. Depths and arms in a breadth-first forest (copied patterns) -/

section geo_space_bfs

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

/-- Copy of `SCForest.N.fd_depth_spec`: the depth of a rooted vertex is attained by a walk. -/
lemma geo_space_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

/-- Copy of `SCForest.N.fd_depth_le_walk`. -/
lemma geo_space_depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) : depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

/-- Copy of `SCForest.N.fd_depth_mem`. -/
lemma geo_space_depth_mem {i : V} (hi : i ∈ X) : depth H X i = 0 :=
  Nat.eq_zero_of_le_zero (geo_space_depth_le_walk hi SimpleGraph.Walk.nil)

/-- Copy of `SCForest.N.fd_rooted_of_adj`. -/
lemma geo_space_rooted_of_adj {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) : Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, hxy.reachable.trans hr⟩

/-- An unrooted vertex has depth `0` (`sInf ∅ = 0`). -/
lemma geo_space_depth_unrooted {x : V} (hx : ¬ Rooted H X x) : depth H X x = 0 := by
  unfold depth
  have : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, p, -⟩
    exact hx ⟨i, hi, p.reachable⟩
  rw [this, Nat.sInf_empty]

/-- The depth is `1`-Lipschitz along walks: `r(u) ≤ |p| + r(v)` for a rooted `v`. -/
lemma geo_space_depth_le_walk_add {u v : V} (hv : Rooted H X v) (p : H.Walk u v) :
    depth H X u ≤ p.length + depth H X v := by
  obtain ⟨i, hi, q, hq⟩ := geo_space_depth_spec hv
  have := geo_space_depth_le_walk hi (p.append q)
  rwa [SimpleGraph.Walk.length_append, hq] at this

/-- Copy of `SCForest.arm_spec` (`SCForestCoreBase.lean`): arms descend one level per step. -/
lemma geo_space_arm_spec {par : V → Option V} (hpar : IsBFSForest H X par) {x : V}
    (hx : Rooted H X x) : ∀ k, k ≤ depth H X x →
      armAt H X par x k = (fun y => (par y).getD y)^[k] x ∧
      Rooted H X (armAt H X par x k) ∧ depth H X (armAt H X par x k) + k = depth H X x
  | 0, _ => by simp [armAt, hx]
  | k + 1, hk => by
    obtain ⟨e, hr, hd⟩ := geo_space_arm_spec hpar hx k (by omega)
    have hnot : armAt H X par x k ∉ X := fun h => by
      rw [geo_space_depth_mem (H := H) h] at hd; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar _).1 ⟨hr, hnot⟩
    have e' : armAt H X par x (k + 1) = (fun y => (par y).getD y)^[k + 1] x := by
      simp [armAt, Nat.min_eq_left hk]
    have hstep : (fun y => (par y).getD y)^[k + 1] x = y := by
      rw [Function.iterate_succ_apply', ← e, hy]; rfl
    refine ⟨e', ?_, ?_⟩
    · rw [e', hstep]; exact geo_space_rooted_of_adj hr hadj.symm
    · rw [e', hstep]; omega

/-- Copy of `SCForest.arm_step`: consecutive arm vertices are adjacent. -/
lemma geo_space_arm_adj {par : V → Option V} (hpar : IsBFSForest H X par) {x : V}
    (hx : Rooted H X x) {k : ℕ} (hk : k < depth H X x) :
    H.Adj (armAt H X par x k) (armAt H X par x (k + 1)) := by
  obtain ⟨e, hr, hd⟩ := geo_space_arm_spec hpar hx k hk.le
  obtain ⟨e1, -, -⟩ := geo_space_arm_spec hpar hx (k + 1) hk
  have hnot : armAt H X par x k ∉ X := fun h => by
    rw [geo_space_depth_mem (H := H) h] at hd; omega
  obtain ⟨y, hy, hadj, -⟩ := (hpar _).1 ⟨hr, hnot⟩
  have : armAt H X par x (k + 1) = y := by
    rw [e1, Function.iterate_succ_apply', ← e, hy]; rfl
  rw [this]; exact hadj

/-- Along the arm, `edist ≤ k − j`. -/
lemma geo_space_edist_arm_le {par : V → Option V} (hpar : IsBFSForest H X par) {x : V}
    (hx : Rooted H X x) {j : ℕ} : ∀ k, j ≤ k → k ≤ depth H X x →
      H.edist (armAt H X par x j) (armAt H X par x k) ≤ ((k - j : ℕ) : ℕ∞) := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _; simp
  | succ k hjk ih =>
    intro hk
    have h1 := ih (by omega)
    have hadj := geo_space_arm_adj hpar hx (k := k) (by omega)
    calc H.edist (armAt H X par x j) (armAt H X par x (k + 1))
        ≤ H.edist (armAt H X par x j) (armAt H X par x k) +
            H.edist (armAt H X par x k) (armAt H X par x (k + 1)) := SimpleGraph.edist_triangle
      _ ≤ ((k - j : ℕ) : ℕ∞) + 1 := add_le_add h1 (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le
      _ = ((k + 1 - j : ℕ) : ℕ∞) := by
          rw [show k + 1 - j = (k - j) + 1 by omega]; push_cast; rfl

/-- **The arm is a geodesic**: `edist_H(armAt x j, armAt x k) = k − j` for `j ≤ k ≤ r(x)`. -/
lemma geo_space_edist_arm {par : V → Option V} (hpar : IsBFSForest H X par) (x : V) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ depth H X x) :
    H.edist (armAt H X par x j) (armAt H X par x k) = ((k - j : ℕ) : ℕ∞) := by
  by_cases hx : Rooted H X x
  · apply le_antisymm (geo_space_edist_arm_le hpar hx k hjk hk)
    obtain ⟨-, -, hdj⟩ := geo_space_arm_spec hpar hx j (hjk.trans hk)
    obtain ⟨-, hrk, hdk⟩ := geo_space_arm_spec hpar hx k hk
    rcases eq_or_ne (H.edist (armAt H X par x j) (armAt H X par x k)) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      have h := geo_space_depth_le_walk_add hrk p
      rw [← hp]
      exact_mod_cast (by omega : k - j ≤ p.length)
  · have h0 := geo_space_depth_unrooted (H := H) (X := X) hx
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0; subst hj0; simp

/-- The endpoints of an edge are at distance `≤ 1`. -/
lemma geo_space_edist_le_one {e : Sym2 V} (he : e ∈ H.edgeSet) {z z' : V} (hz : z ∈ e)
    (hz' : z' ∈ e) : H.edist z z' ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases hzz : z = z'
  · exact Or.inr hzz
  · left
    have := (Sym2.mem_and_mem_iff hzz).1 ⟨hz, hz'⟩
    rw [this, SimpleGraph.mem_edgeSet] at he
    exact he

end geo_space_bfs

/-! ## 2. Part (i): the spacing count -/

/-- **[GEO-SPACE] (i)** (the first conjunct of `GeoSpaceStmt`, verbatim). -/
theorem geo_space_part1 : ∀ R₀ L : ℕ, 2 * R₀ < L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
      (par : V → Option V), IsBFSForest H X par →
      ∀ Z : Finset V, Z ⊆ ncEnds H X par L → ∀ (x : V) (k₀ k₁ : ℕ), k₀ ≤ k₁ →
        k₁ ≤ depth H X x →
        (((Icc k₀ k₁).filter (fun k => setEDist H (armAt H X par x k) Z ≤ (R₀ : ℕ∞))).card : ℝ) ≤
          (4 * (R₀ : ℝ) + 2) * (1 + ((k₁ - k₀ : ℕ) : ℝ) / ((L : ℝ) - 2 * R₀)) := by
  intro R₀ L hRL V _ _ H X par hpar Z hZ x k₀ k₁ hk01 hk1
  set S := (Icc k₀ k₁).filter (fun k => setEDist H (armAt H X par x k) Z ≤ (R₀ : ℕ∞)) with hS
  classical
  have hSmem : ∀ k ∈ S, k₀ ≤ k ∧ k ≤ k₁ ∧ setEDist H (armAt H X par x k) Z ≤ (R₀ : ℕ∞) := by
    intro k hk
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hk
    exact ⟨hk.1.1, hk.1.2, hk.2⟩
  have hdep : ∀ k ∈ S, k ≤ depth H X x := fun k hk => (hSmem k hk).2.1.trans hk1
  -- `k` is within `R₀` of an endpoint of the non-crowded chord `e`
  let NearCh : ℕ → Sym2 V → Prop := fun k e => e ∈ chords H X par ∧ ¬ Crowded H X par L e ∧
    ∃ z ∈ e, H.edist (armAt H X par x k) z ≤ (R₀ : ℕ∞)
  have F1 : ∀ k ∈ S, ∃ e, NearCh k e := by
    intro k hk
    have h := (hSmem k hk).2.2
    unfold setEDist at h
    obtain ⟨z, hzZ, hzd⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top R₀)).1 h
    have hz := hZ hzZ
    unfold ncEnds at hz
    obtain ⟨e, he, hnc, hze⟩ := (Finset.mem_filter.1 hz).2
    exact ⟨e, he, hnc, z, hze, hzd⟩
  have F2 : ∀ k k' e, k ≤ k' → k' ≤ depth H X x → NearCh k e → NearCh k' e →
      k' ≤ k + (2 * R₀ + 1) := by
    intro k k' e hkk' hk' h h'
    obtain ⟨he, -, z, hz, hzd⟩ := h
    obtain ⟨-, -, z', hz', hzd'⟩ := h'
    have hE : e ∈ H.edgeSet := (Finset.mem_filter.1 he).2.1
    have h1 := geo_space_edist_le_one hE hz hz'
    have hgeo := geo_space_edist_arm hpar x hkk' hk'
    have htri : H.edist (armAt H X par x k) (armAt H X par x k') ≤ (R₀ : ℕ∞) + (1 + R₀) :=
      calc H.edist (armAt H X par x k) (armAt H X par x k')
          ≤ H.edist (armAt H X par x k) z + H.edist z (armAt H X par x k') :=
            SimpleGraph.edist_triangle
        _ ≤ H.edist (armAt H X par x k) z + (H.edist z z' + H.edist z' (armAt H X par x k')) :=
            add_le_add le_rfl SimpleGraph.edist_triangle
        _ ≤ (R₀ : ℕ∞) + (1 + R₀) :=
            add_le_add hzd (add_le_add h1 (by rw [SimpleGraph.edist_comm]; exact hzd'))
    rw [hgeo] at htri
    have : k' - k ≤ R₀ + (1 + R₀) := by exact_mod_cast htri
    omega
  have F3 : ∀ k k' e f, k ≤ k' → k' ≤ depth H X x → NearCh k e → NearCh k' f → e ≠ f →
      L < (k' - k) + 2 * R₀ := by
    intro k k' e f hkk' hk' h h' hef
    obtain ⟨-, hnc, z, hz, hzd⟩ := h
    obtain ⟨hf, -, w, hw, hwd⟩ := h'
    by_contra hlt
    rw [not_lt] at hlt
    have hgeo := geo_space_edist_arm hpar x hkk' hk'
    have htri : H.edist z w ≤ (R₀ : ℕ∞) + (((k' - k : ℕ) : ℕ∞) + R₀) :=
      calc H.edist z w ≤ H.edist z (armAt H X par x k) + H.edist (armAt H X par x k) w :=
            SimpleGraph.edist_triangle
        _ ≤ H.edist z (armAt H X par x k) + (H.edist (armAt H X par x k) (armAt H X par x k') +
              H.edist (armAt H X par x k') w) := add_le_add le_rfl SimpleGraph.edist_triangle
        _ ≤ (R₀ : ℕ∞) + (((k' - k : ℕ) : ℕ∞) + R₀) :=
            add_le_add (by rw [SimpleGraph.edist_comm]; exact hzd) (add_le_add hgeo.le hwd)
    have hL : H.edist z w ≤ (L : ℕ∞) :=
      htri.trans (by exact_mod_cast (by omega : R₀ + ((k' - k) + R₀) ≤ L))
    have hne : H.edist z w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hL
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hpl : p.length ≤ L := by rw [← hp] at hL; exact_mod_cast hL
    exact hnc ⟨f, hf, Ne.symm hef, z, hz, w, hw, p, hpl⟩
  -- the leaders: the first near position of each chord
  set T := S.filter (fun t => ∃ e, NearCh t e ∧ ∀ k' ∈ S, k' < t → ¬ NearCh k' e) with hT
  have hcover : S ⊆ T.biUnion (fun t => Icc t (t + (2 * R₀ + 1))) := by
    intro k hk
    obtain ⟨e, he⟩ := F1 k hk
    set s' := S.filter (fun k' => NearCh k' e) with hs'
    have hks' : k ∈ s' := Finset.mem_filter.2 ⟨hk, he⟩
    have hne : s'.Nonempty := ⟨k, hks'⟩
    have hts' : s'.min' hne ∈ s' := Finset.min'_mem s' hne
    have htS : s'.min' hne ∈ S := (Finset.mem_filter.1 hts').1
    have hte : NearCh (s'.min' hne) e := (Finset.mem_filter.1 hts').2
    have htk : s'.min' hne ≤ k := Finset.min'_le s' k hks'
    have htT : s'.min' hne ∈ T := by
      refine Finset.mem_filter.2 ⟨htS, e, hte, fun k' hk'S hk't hk'e => ?_⟩
      have := Finset.min'_le s' k' (Finset.mem_filter.2 ⟨hk'S, hk'e⟩)
      omega
    have hkt := F2 (s'.min' hne) k e htk (hdep k hk) hte he
    exact Finset.mem_biUnion.2 ⟨s'.min' hne, htT, Finset.mem_Icc.2 ⟨htk, hkt⟩⟩
  have hcard1 : S.card ≤ T.card * (2 * R₀ + 2) := by
    calc S.card ≤ (T.biUnion (fun t => Icc t (t + (2 * R₀ + 1)))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ t ∈ T, (Icc t (t + (2 * R₀ + 1))).card := Finset.card_biUnion_le
      _ = ∑ _t ∈ T, (2 * R₀ + 2) := by
          apply Finset.sum_congr rfl; intro t _; rw [Nat.card_Icc]; omega
      _ = T.card * (2 * R₀ + 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hsep : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + (L - 2 * R₀) ≤ t' := by
    intro t ht t' ht' hlt
    obtain ⟨htS, -⟩ := Finset.mem_filter.1 ht
    obtain ⟨ht'S, e', he', hmin⟩ := Finset.mem_filter.1 ht'
    obtain ⟨f, hf⟩ := F1 t htS
    have hfe : f ≠ e' := by
      rintro rfl; exact hmin t htS hlt hf
    have := F3 t t' f e' hlt.le (hdep t' ht'S) hf he' hfe
    omega
  have hcard2 : T.card * (L - 2 * R₀) ≤ (k₁ - k₀) + (L - 2 * R₀) := by
    have hdisj : (T : Set ℕ).PairwiseDisjoint (fun t => Ico t (t + (L - 2 * R₀))) := by
      intro t ht t' ht' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm hm'
      rw [Finset.mem_Ico] at hm hm'
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsep t ht t' ht' h; omega
      · have := hsep t' ht' t ht h; omega
    have hsub : T.biUnion (fun t => Ico t (t + (L - 2 * R₀))) ⊆ Ico k₀ (k₁ + (L - 2 * R₀)) := by
      intro m hm
      obtain ⟨t, ht, hm⟩ := Finset.mem_biUnion.1 hm
      have := hSmem t (Finset.mem_filter.1 ht).1
      rw [Finset.mem_Ico] at hm ⊢
      omega
    have hsumD : ∑ t ∈ T, (Ico t (t + (L - 2 * R₀))).card = T.card * (L - 2 * R₀) := by
      simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul]
    calc T.card * (L - 2 * R₀) = ∑ t ∈ T, (Ico t (t + (L - 2 * R₀))).card := hsumD.symm
      _ = (T.biUnion (fun t => Ico t (t + (L - 2 * R₀)))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Ico k₀ (k₁ + (L - 2 * R₀))).card := Finset.card_le_card hsub
      _ = (k₁ - k₀) + (L - 2 * R₀) := by rw [Nat.card_Ico]; omega
  -- real arithmetic
  have hDpos : 0 < L - 2 * R₀ := by omega
  have hDr : ((L - 2 * R₀ : ℕ) : ℝ) = (L : ℝ) - 2 * R₀ := by
    rw [Nat.cast_sub hRL.le]; push_cast; ring
  rw [← hDr]
  have hDr' : (0 : ℝ) < ((L - 2 * R₀ : ℕ) : ℝ) := by exact_mod_cast hDpos
  have hm : (T.card : ℝ) ≤ 1 + ((k₁ - k₀ : ℕ) : ℝ) / ((L - 2 * R₀ : ℕ) : ℝ) := by
    have h2 : (T.card : ℝ) * ((L - 2 * R₀ : ℕ) : ℝ) ≤ ((k₁ - k₀ : ℕ) : ℝ) + ((L - 2 * R₀ : ℕ) : ℝ) := by
      exact_mod_cast hcard2
    rw [one_add_div hDr'.ne', le_div_iff₀ hDr']
    linarith
  have h1 : (S.card : ℝ) ≤ T.card * (2 * R₀ + 2) := by exact_mod_cast hcard1
  have hR : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  calc (S.card : ℝ) ≤ T.card * (2 * R₀ + 2) := h1
    _ ≤ (1 + ((k₁ - k₀ : ℕ) : ℝ) / ((L - 2 * R₀ : ℕ) : ℝ)) * (4 * R₀ + 2) :=
        mul_le_mul hm (by linarith) (by positivity) (by positivity)
    _ = (4 * (R₀ : ℝ) + 2) * (1 + ((k₁ - k₀ : ℕ) : ℝ) / ((L - 2 * R₀ : ℕ) : ℝ)) := by ring

/-! ## 3. Part (ii): the exponential form -/

/-- **[GEO-SPACE] (ii)** (the second conjunct of `GeoSpaceStmt`, verbatim). -/
theorem geo_space_part2 : ∀ A δ ρ : ℝ, 0 < A → 0 < δ → 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ,
    ∀ L : ℕ, L₀ ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
      (par : V → Option V), IsBFSForest H X par →
      ∀ Z : Finset V, Z ⊆ ncEnds H X par L → ∀ (x : V) (k₀ k₁ : ℕ), k₀ ≤ k₁ →
        k₁ ≤ depth H X x →
        ∑ k ∈ Icc k₀ k₁, A * expDistWt H δ (armAt H X par x k) Z ≤ C + ρ * ((k₁ - k₀ : ℕ) : ℝ) := by
  intro A δ ρ hA hδ hρ
  set R₀ : ℕ := ⌈2 * A / (δ * ρ)⌉₊ with hR₀
  have hR0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  -- the cutoff: `A e^{−δ(R₀+1)} ≤ ρ/2`
  have hcut : A * Real.exp (-δ * ((R₀ : ℝ) + 1)) ≤ ρ / 2 := by
    have h1 : 2 * A / (δ * ρ) ≤ (R₀ : ℝ) := Nat.le_ceil _
    have h2 : 2 * A ≤ (R₀ : ℝ) * (δ * ρ) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have h3 := Real.add_one_le_exp (δ * ((R₀ : ℝ) + 1))
    have h5 : 0 < Real.exp (-δ * ((R₀ : ℝ) + 1)) := Real.exp_pos _
    have hρδ : 0 ≤ ρ * δ := (mul_pos hρ hδ).le
    have hmul : ρ / 2 * (δ * ((R₀ : ℝ) + 1) + 1) ≤ ρ / 2 * Real.exp (δ * ((R₀ : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hu : A ≤ ρ / 2 * Real.exp (δ * ((R₀ : ℝ) + 1)) := by nlinarith
    have hz : δ * ((R₀ : ℝ) + 1) + -δ * ((R₀ : ℝ) + 1) = 0 := by ring
    calc A * Real.exp (-δ * ((R₀ : ℝ) + 1))
        ≤ (ρ / 2 * Real.exp (δ * ((R₀ : ℝ) + 1))) * Real.exp (-δ * ((R₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hu h5.le
      _ = ρ / 2 * Real.exp (δ * ((R₀ : ℝ) + 1) + -δ * ((R₀ : ℝ) + 1)) := by
          rw [Real.exp_add]; ring
      _ = ρ / 2 := by rw [hz, Real.exp_zero, mul_one]
  set M : ℕ := ⌈2 * A * (4 * (R₀ : ℝ) + 2) / ρ⌉₊ with hM
  refine ⟨A * (4 * R₀ + 2) + ρ / 2, by positivity, 2 * R₀ + 1 + M, ?_⟩
  intro L hL V _ _ H X par hpar Z hZ x k₀ k₁ hk01 hk1
  have hRL : 2 * R₀ < L := by omega
  have hcnt := geo_space_part1 R₀ L hRL V H X par hpar Z hZ x k₀ k₁ hk01 hk1
  have hDpos : (0 : ℝ) < (L : ℝ) - 2 * R₀ := by
    have : ((2 * R₀ : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast hRL
    push_cast at this; linarith
  have hcoef : A * (4 * (R₀ : ℝ) + 2) / ((L : ℝ) - 2 * R₀) ≤ ρ / 2 := by
    have h1 : 2 * A * (4 * (R₀ : ℝ) + 2) / ρ ≤ (M : ℝ) := Nat.le_ceil _
    have h2 : ((2 * R₀ + 1 + M : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    push_cast at h2
    have h3 : 2 * A * (4 * (R₀ : ℝ) + 2) / ρ ≤ (L : ℝ) - 2 * R₀ := by linarith
    rw [div_le_iff₀ hρ] at h3
    rw [div_le_iff₀ hDpos]
    linarith
  -- the weights
  have hw1 : ∀ v, expDistWt H δ v Z ≤ 1 := by
    intro v
    unfold expDistWt
    split_ifs
    · exact zero_le_one
    · rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ ((setEDist H v Z).toNat : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hwfar : ∀ v, ¬ setEDist H v Z ≤ (R₀ : ℕ∞) → A * expDistWt H δ v Z ≤ ρ / 2 := by
    intro v hv
    unfold expDistWt
    split_ifs with htop
    · rw [mul_zero]; positivity
    · have hlt : R₀ < (setEDist H v Z).toNat := by
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
        rw [← hn] at hv ⊢
        rw [ENat.toNat_natCast]
        exact_mod_cast not_le.1 hv
      have hle : (R₀ : ℝ) + 1 ≤ ((setEDist H v Z).toNat : ℝ) := by exact_mod_cast hlt
      have hexp : -δ * ((setEDist H v Z).toNat : ℝ) ≤ -δ * ((R₀ : ℝ) + 1) := by nlinarith
      calc A * Real.exp (-δ * ((setEDist H v Z).toNat : ℝ))
          ≤ A * Real.exp (-δ * ((R₀ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hA.le
        _ ≤ ρ / 2 := hcut
  -- split the sum into near and far positions
  rw [← Finset.sum_filter_add_sum_filter_not (Icc k₀ k₁)
    (fun k => setEDist H (armAt H X par x k) Z ≤ (R₀ : ℕ∞))]
  set S := (Icc k₀ k₁).filter (fun k => setEDist H (armAt H X par x k) Z ≤ (R₀ : ℕ∞)) with hS
  set S' := (Icc k₀ k₁).filter (fun k => ¬ setEDist H (armAt H X par x k) Z ≤ (R₀ : ℕ∞))
    with hS'
  have hsum1 : ∑ k ∈ S, A * expDistWt H δ (armAt H X par x k) Z ≤ A * S.card := by
    calc ∑ k ∈ S, A * expDistWt H δ (armAt H X par x k) Z ≤ ∑ _k ∈ S, A :=
          Finset.sum_le_sum (fun k _ => by
            have := hw1 (armAt H X par x k); nlinarith)
      _ = A * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum2 : ∑ k ∈ S', A * expDistWt H δ (armAt H X par x k) Z ≤ ρ / 2 * S'.card := by
    calc ∑ k ∈ S', A * expDistWt H δ (armAt H X par x k) Z ≤ ∑ _k ∈ S', ρ / 2 :=
          Finset.sum_le_sum (fun k hk => hwfar _ (Finset.mem_filter.1 hk).2)
      _ = ρ / 2 * S'.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hS'card : (S'.card : ℝ) ≤ ((k₁ - k₀ : ℕ) : ℝ) + 1 := by
    have : S'.card ≤ (k₁ - k₀) + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  set K : ℝ := ((k₁ - k₀ : ℕ) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hexp : A * ((4 * (R₀ : ℝ) + 2) * (1 + K / ((L : ℝ) - 2 * R₀))) =
      A * (4 * R₀ + 2) + (A * (4 * R₀ + 2) / ((L : ℝ) - 2 * R₀)) * K := by
    ring
  have hmid : (A * (4 * R₀ + 2) / ((L : ℝ) - 2 * R₀)) * K ≤ ρ / 2 * K :=
    mul_le_mul_of_nonneg_right hcoef hK0
  have hAS : A * S.card ≤ A * ((4 * (R₀ : ℝ) + 2) * (1 + K / ((L : ℝ) - 2 * R₀))) :=
    mul_le_mul_of_nonneg_left hcnt hA.le
  have hS'2 : ρ / 2 * S'.card ≤ ρ / 2 * (K + 1) :=
    mul_le_mul_of_nonneg_left hS'card (by positivity)
  linarith

/-! ## 4. The node theorem -/

/-- **[GEO-SPACE] `geo_space` proved** (the frozen type `GeoSpaceStmt`, no hypotheses). -/
theorem geo_space : GeoSpaceStmt := ⟨geo_space_part1, geo_space_part2⟩

end N

/-- **[GEO-SPACE] proved** (the frozen type `GeoSpaceStmt`; alias of `N.geo_space`). -/
theorem geo_space_proof : GeoSpaceStmt := N.geo_space

end SCArms
end CritFPTAS
