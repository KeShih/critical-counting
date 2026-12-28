import CritFPTAS.SCClkSibMajN_presc_bulk_asg
import CritFPTAS.SCClkSibMajN_presc_bulk_iso

/-!
# SIB-MAJ `presc_bulk`, part TRANS: transport along a ball isomorphism, and glue (sorry-free)

* `asg_transport`: the functional `asg` is invariant under a bijection of the relevant sites that
  preserves distances and primitives; `asg_congr_ex` (exponents only matter on the pivots).
* `pb_sum_indep_image`, `pb_Zf_image`, `pb_occf_image`, `pb_occ2f_image`, `pb_covf_image`: at a
  constant activity, partition functions, occupancies and covariances of subsets of a ball are
  invariant under a graph isomorphism of the ball.
* `pb_edist_map_le`, `pb_restr_edist_image`: distances inside the ball are preserved.
* `pb_mem_of_edist`, `pb_ball_card` (at most `(Δ+1)^R` sites within `R`), `pb_path_dist` (a path of
  distinct sites out of the centre of a tree ball is a geodesic).
(SIBMAJ-design.md §4 PRESC-BULK: "Compare with an arbitrary bulk instance".)
Reused: `PB.pb_par_ex`, `pb_par_uniq`, `pb_no_level`, `pb_nbr_level` (part TREE); Mathlib
`Finset.sum_nbij'`, `SimpleGraph.Walk.map`, `Function.invFunOn`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS.SCClkSib.SM.PB

section transport

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

open Classical in
/-- **Transport** of the functional along a bijection of the relevant sites. -/
theorem asg_transport (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (Act : Finset ℕ)
    (pos₁ : ℕ → V₁) (pos₂ : ℕ → V₂) (ex : ℕ → ℕ) (P₁ : V₁ → ℝ) (Pv₁ U₁ : ℕ → V₁ → ℝ)
    (P₂ : V₂ → ℝ) (Pv₂ U₂ : ℕ → V₂ → ℝ) (R n : ℕ) (B₁ : Finset V₁) (e : V₁ → V₂)
    (hinj : Set.InjOn e B₁)
    (hB₁ : ∀ z, H₁.edist (pos₁ n) z ≤ (R : ℕ∞) → z ∈ B₁)
    (hB₂ : ∀ z', H₂.edist (pos₂ n) z' ≤ (R : ℕ∞) → ∃ z ∈ B₁, e z = z')
    (hd : ∀ z ∈ B₁, ∀ i ∈ Act, H₁.edist (pos₁ i) z = H₂.edist (pos₂ i) (e z))
    (hdn : ∀ z ∈ B₁, H₁.edist (pos₁ n) z = H₂.edist (pos₂ n) (e z))
    (hP : ∀ z ∈ B₁, P₁ z = P₂ (e z)) (hPv : ∀ z ∈ B₁, ∀ i ∈ Act, Pv₁ i z = Pv₂ i (e z))
    (hU : ∀ z ∈ B₁, ∀ i ∈ Act, U₁ i z = U₂ i (e z)) :
    asg H₁ Act pos₁ ex P₁ Pv₁ U₁ R n = asg H₂ Act pos₂ ex P₂ Pv₂ U₂ R n := by
  unfold asg
  set f₁ : V₁ → ℝ := fun z => if asgNear H₁ Act pos₁ R z n then
    asgTerm H₁ Act pos₁ ex P₁ Pv₁ U₁ R z else 0
  set f₂ : V₂ → ℝ := fun z => if asgNear H₂ Act pos₂ R z n then
    asgTerm H₂ Act pos₂ ex P₂ Pv₂ U₂ R z else 0
  have h1 : ∑ z, f₁ z = ∑ z ∈ B₁, f₁ z := by
    symm; refine sum_subset (subset_univ _) fun z _ hz => ?_
    simp only [f₁]; rw [if_neg (fun h => hz (hB₁ z h.2.1))]
  have h2 : ∑ z, f₂ z = ∑ z ∈ B₁.image e, f₂ z := by
    symm; refine sum_subset (subset_univ _) fun z' _ hz' => ?_
    simp only [f₂]
    rw [if_neg (fun h => by
      obtain ⟨z, hz, rfl⟩ := hB₂ z' h.2.1
      exact hz' (mem_image_of_mem e hz))]
  rw [h1, h2, sum_image hinj]
  refine sum_congr rfl fun z hz => ?_
  have hnear : asgNear H₁ Act pos₁ R z n ↔ asgNear H₂ Act pos₂ R (e z) n := by
    unfold asgNear
    rw [hdn z hz]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, b, fun i hi => by rw [← hd z hz i hi]; exact c i hi⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, b, fun i hi => by rw [hd z hz i hi]; exact c i hi⟩
  have hUR : ∀ i ∈ Act, asgUR H₁ pos₁ U₁ R i z = asgUR H₂ pos₂ U₂ R i (e z) := fun i hi => by
    unfold asgUR; rw [hd z hz i hi, hU z hz i hi]
  have hterm : asgTerm H₁ Act pos₁ ex P₁ Pv₁ U₁ R z = asgTerm H₂ Act pos₂ ex P₂ Pv₂ U₂ R (e z) := by
    unfold asgTerm asgJ
    have hk : (∃ i ∈ Act, H₁.edist (pos₁ i) z ≤ 1) ↔ (∃ i ∈ Act, H₂.edist (pos₂ i) (e z) ≤ 1) := by
      constructor
      · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [← hd z hz i hi]; exact h⟩
      · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [hd z hz i hi]; exact h⟩
    have e1 : ∏ i ∈ Act, (1 + asgUR H₁ pos₁ U₁ R i z) ^ ex i =
        ∏ i ∈ Act, (1 + asgUR H₂ pos₂ U₂ R i (e z)) ^ ex i :=
      prod_congr rfl fun i hi => by rw [hUR i hi]
    have e2 : ∑ i ∈ Act, (ex i : ℝ) * asgUR H₁ pos₁ U₁ R i z =
        ∑ i ∈ Act, (ex i : ℝ) * asgUR H₂ pos₂ U₂ R i (e z) :=
      sum_congr rfl fun i hi => by rw [hUR i hi]
    have e3 : ∑ i ∈ Act, (ex i : ℝ) * (P₁ z - Pv₁ i z) * asgUR H₁ pos₁ U₁ R i z =
        ∑ i ∈ Act, (ex i : ℝ) * (P₂ (e z) - Pv₂ i (e z)) * asgUR H₂ pos₂ U₂ R i (e z) :=
      sum_congr rfl fun i hi => by rw [hUR i hi, hPv z hz i hi, hP z hz]
    rw [e1, e2, e3, hP z hz]
    simp only [hk]
  simp only [f₁, f₂]
  by_cases hN : asgNear H₁ Act pos₁ R z n
  · rw [if_pos hN, if_pos (hnear.1 hN), hterm]
  · rw [if_neg hN, if_neg (fun h => hN (hnear.2 h))]

/-- Sums over independent sets of a subset of a ball are invariant under a graph isomorphism of
the ball. -/
theorem pb_sum_indep_image (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] {B : Finset V₁} {e : V₁ → V₂} (hinj : Set.InjOn e B)
    (hadj : ∀ u ∈ B, ∀ v ∈ B, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) {S : Finset V₁} (hS : S ⊆ B)
    (g : Finset V₂ → ℝ) :
    ∑ J ∈ indepSets G₁ S, g (J.image e) = ∑ J ∈ indepSets G₂ (S.image e), g J := by
  refine sum_nbij' (fun J => J.image e) (fun J' => S.filter (fun v => e v ∈ J')) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [SCClock.mem_indepSets] at hJ ⊢
    refine ⟨image_subset_image hJ.1, fun a ha b hb => ?_⟩
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 ha
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hb
    rw [← hadj a₀ (hS (hJ.1 ha₀)) b₀ (hS (hJ.1 hb₀))]
    exact hJ.2 a₀ ha₀ b₀ hb₀
  · intro J' hJ'
    rw [SCClock.mem_indepSets] at hJ' ⊢
    refine ⟨filter_subset _ _, fun a ha b hb => ?_⟩
    rw [mem_filter] at ha hb
    rw [hadj a (hS ha.1) b (hS hb.1)]
    exact hJ'.2 _ ha.2 _ hb.2
  · intro J hJ
    rw [SCClock.mem_indepSets] at hJ
    ext v
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hv, w, hw, hwe⟩
      rwa [← hinj (hS (hJ.1 hw)) (hS hv) hwe]
    · intro hv; exact ⟨hJ.1 hv, v, hv, rfl⟩
  · intro J' hJ'
    rw [SCClock.mem_indepSets] at hJ'
    ext v'
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hv'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (hJ'.1 hv')
      exact ⟨v, ⟨hv, hv'⟩, rfl⟩
  · intro J _; rfl

variable (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
  {B : Finset V₁} {e : V₁ → V₂}

theorem pb_card_image_of_sub (hinj : Set.InjOn e B) {J : Finset V₁} (hJ : J ⊆ B) :
    (J.image e).card = J.card :=
  card_image_of_injOn fun a ha b hb h => hinj (hJ ha) (hJ hb) h

theorem pb_Zf_image (hinj : Set.InjOn e B) (hadj : ∀ u ∈ B, ∀ v ∈ B, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (lam : ℝ) {S : Finset V₁} (hS : S ⊆ B) :
    SCGen.Zf G₁ (fun _ => lam) S = SCGen.Zf G₂ (fun _ => lam) (S.image e) := by
  unfold SCGen.Zf
  rw [← pb_sum_indep_image G₁ G₂ hinj hadj hS (fun J => ∏ _v ∈ J, lam)]
  refine sum_congr rfl fun J hJ => ?_
  rw [SCClock.mem_indepSets] at hJ
  rw [prod_const, prod_const, pb_card_image_of_sub hinj (hJ.1.trans hS)]

theorem pb_occf_image (hinj : Set.InjOn e B) (hadj : ∀ u ∈ B, ∀ v ∈ B, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (lam : ℝ) {S : Finset V₁} (hS : S ⊆ B) {w : V₁} (hw : w ∈ B) :
    SCGen.occf G₁ (fun _ => lam) S w = SCGen.occf G₂ (fun _ => lam) (S.image e) (e w) := by
  unfold SCGen.occf
  rw [pb_Zf_image G₁ G₂ hinj hadj lam hS, sum_filter, sum_filter]
  rw [← pb_sum_indep_image G₁ G₂ hinj hadj hS (fun J => if e w ∈ J then ∏ _v ∈ J, lam else 0)]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [SCClock.mem_indepSets] at hJ
  have hmem : w ∈ J ↔ e w ∈ J.image e := by
    constructor
    · exact mem_image_of_mem e
    · intro h
      obtain ⟨v, hv, hve⟩ := mem_image.1 h
      rwa [← hinj (hS (hJ.1 hv)) hw hve]
  simp only [hmem, prod_const, pb_card_image_of_sub hinj (hJ.1.trans hS)]

theorem pb_occ2f_image (hinj : Set.InjOn e B)
    (hadj : ∀ u ∈ B, ∀ v ∈ B, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (lam : ℝ) {S : Finset V₁} (hS : S ⊆ B) {w w' : V₁} (hw : w ∈ B) (hw' : w' ∈ B) :
    SCGen.occ2f G₁ (fun _ => lam) S w w' =
      SCGen.occ2f G₂ (fun _ => lam) (S.image e) (e w) (e w') := by
  unfold SCGen.occ2f
  rw [pb_Zf_image G₁ G₂ hinj hadj lam hS, sum_filter, sum_filter]
  rw [← pb_sum_indep_image G₁ G₂ hinj hadj hS
    (fun J => if e w ∈ J ∧ e w' ∈ J then ∏ _v ∈ J, lam else 0)]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [SCClock.mem_indepSets] at hJ
  have hmem : ∀ u ∈ B, (u ∈ J ↔ e u ∈ J.image e) := fun u hu => by
    constructor
    · exact mem_image_of_mem e
    · intro h
      obtain ⟨v, hv, hve⟩ := mem_image.1 h
      rwa [← hinj (hS (hJ.1 hv)) hu hve]
  simp only [hmem w hw, hmem w' hw', prod_const, pb_card_image_of_sub hinj (hJ.1.trans hS)]

theorem pb_covf_image (hinj : Set.InjOn e B)
    (hadj : ∀ u ∈ B, ∀ v ∈ B, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (lam : ℝ) {S : Finset V₁} (hS : S ⊆ B) {w w' : V₁} (hw : w ∈ B) (hw' : w' ∈ B) :
    SCGen.covf G₁ (fun _ => lam) S w w' =
      SCGen.covf G₂ (fun _ => lam) (S.image e) (e w) (e w') := by
  unfold SCGen.covf
  rw [pb_occ2f_image G₁ G₂ hinj hadj lam hS hw hw', pb_occf_image G₁ G₂ hinj hadj lam hS hw,
    pb_occf_image G₁ G₂ hinj hadj lam hS hw']

theorem pb_image_erase (hinj : Set.InjOn e B) {S : Finset V₁} (hS : S ⊆ B) {y : V₁} (hy : y ∈ B) :
    (S.erase y).image e = (S.image e).erase (e y) := by
  ext v'
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨v, ⟨hne, hv⟩, rfl⟩
    exact ⟨fun h => hne (hinj (hS hv) hy h), v, hv, rfl⟩
  · rintro ⟨hne, v, hv, rfl⟩
    exact ⟨v, ⟨fun h => hne (h ▸ rfl), hv⟩, rfl⟩

theorem pb_image_delN (hinj : Set.InjOn e B)
    (hadj : ∀ u ∈ B, ∀ v ∈ B, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) {S : Finset V₁} (hS : S ⊆ B)
    {y : V₁} (hy : y ∈ B) : (delN G₁ S y).image e = delN G₂ (S.image e) (e y) := by
  unfold delN
  ext v'
  simp only [mem_image, mem_filter, mem_erase]
  constructor
  · rintro ⟨v, ⟨⟨hne, hv⟩, hna⟩, rfl⟩
    exact ⟨⟨fun h => hne (hinj (hS hv) hy h), v, hv, rfl⟩, by rwa [← hadj y hy v (hS hv)]⟩
  · rintro ⟨⟨hne, v, hv, rfl⟩, hna⟩
    exact ⟨v, ⟨⟨fun h => hne (h ▸ rfl), hv⟩, by rwa [hadj y hy v (hS hv)]⟩, rfl⟩

end transport

/-- Exponents only matter on the pivots. -/
theorem asg_congr_ex {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (Act : Finset ℕ) (pos : ℕ → V) {ex ex' : ℕ → ℕ} (hex : ∀ i ∈ Act, ex i = ex' i)
    (P : V → ℝ) (Pv U : ℕ → V → ℝ) (R n : ℕ) :
    asg H Act pos ex P Pv U R n = asg H Act pos ex' P Pv U R n := by
  unfold asg asgTerm asgJ
  refine sum_congr rfl fun z _ => ?_
  have e1 : ∏ i ∈ Act, (1 + asgUR H pos U R i z) ^ ex i =
      ∏ i ∈ Act, (1 + asgUR H pos U R i z) ^ ex' i := prod_congr rfl fun i hi => by rw [hex i hi]
  have e2 : ∑ i ∈ Act, (ex i : ℝ) * asgUR H pos U R i z =
      ∑ i ∈ Act, (ex' i : ℝ) * asgUR H pos U R i z := sum_congr rfl fun i hi => by rw [hex i hi]
  have e3 : ∑ i ∈ Act, (ex i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z =
      ∑ i ∈ Act, (ex' i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z :=
    sum_congr rfl fun i hi => by rw [hex i hi]
  rw [e1, e2, e3]

/-- Graph homomorphisms do not increase distances. -/
theorem pb_edist_map_le {W₁ W₂ : Type} {G : SimpleGraph W₁} {G' : SimpleGraph W₂} (f : G →g G')
    (u v : W₁) : G'.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · rw [h]; exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top h
    rw [← hp]
    exact (G'.edist_le (p.map f)).trans (by rw [Walk.length_map])

section restr

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {B : Finset V₁} {e : V₁ → V₂}

theorem pb_restr_edist_image (hinj : Set.InjOn e B)
    (hadj : ∀ u ∈ B, ∀ v ∈ B, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) {u v : V₁} (hu : u ∈ B)
    (hv : v ∈ B) :
    (SCClkRows.restr G₂ (B.image e)).edist (e u) (e v) = (SCClkRows.restr G₁ B).edist u v := by
  haveI : Nonempty V₁ := ⟨u⟩
  let φ : SCClkRows.restr G₁ B →g SCClkRows.restr G₂ (B.image e) :=
    ⟨e, fun {a b} h => ⟨(hadj a h.2.1 b h.2.2).1 h.1, mem_image_of_mem e h.2.1,
      mem_image_of_mem e h.2.2⟩⟩
  have hex : ∀ b ∈ B.image e, ∃ a ∈ B, e a = b := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb; exact ⟨a, ha, rfl⟩
  let g := Function.invFunOn e (B : Set V₁)
  have hg1 : ∀ b ∈ B.image e, g b ∈ B := fun b hb => by
    obtain ⟨a, ha, h⟩ := hex b hb
    exact Function.invFunOn_mem (f := e) (s := (B : Set V₁)) ⟨a, ha, h⟩
  have hg2 : ∀ b ∈ B.image e, e (g b) = b := fun b hb => by
    obtain ⟨a, ha, h⟩ := hex b hb
    exact Function.invFunOn_eq (f := e) (s := (B : Set V₁)) ⟨a, ha, h⟩
  let ψ : SCClkRows.restr G₂ (B.image e) →g SCClkRows.restr G₁ B :=
    ⟨g, fun {a b} h => ⟨(hadj _ (hg1 a h.2.1) _ (hg1 b h.2.2)).2
      (by rw [hg2 a h.2.1, hg2 b h.2.2]; exact h.1), hg1 a h.2.1, hg1 b h.2.2⟩⟩
  have hgi : ∀ a ∈ B, g (e a) = a := fun a ha =>
    hinj (hg1 _ (mem_image_of_mem e ha)) ha (hg2 _ (mem_image_of_mem e ha))
  refine le_antisymm (pb_edist_map_le φ u v) ?_
  have := pb_edist_map_le ψ (e u) (e v)
  change (SCClkRows.restr G₁ B).edist (g (e u)) (g (e v)) ≤ _ at this
  rwa [hgi u hu, hgi v hv] at this

end restr

section glue

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pb_mem_of_edist (G : SimpleGraph V) {T : Finset V} {u v : V}
    (h : (SCClkRows.restr G T).edist u v ≠ ⊤) (hu : u ∈ T) : v ∈ T := by
  obtain ⟨p, -⟩ := exists_walk_of_edist_ne_top h
  cases hp : p.reverse with
  | nil => exact hu
  | cons hadj _ => exact hadj.2.1

/-- At most `(Δ+1)^R` sites within distance `R`. -/
theorem pb_ball_card {H : SimpleGraph V} [DecidableRel H.Adj] {Δ : ℕ} (hdeg : ∀ v, H.degree v ≤ Δ)
    (x : V) : ∀ R : ℕ, ((univ.filter (fun z => H.edist x z ≤ (R : ℕ∞))).card : ℝ) ≤
      ((Δ : ℝ) + 1) ^ R := by
  classical
  intro R
  induction R with
  | zero =>
    have : univ.filter (fun z => H.edist x z ≤ ((0 : ℕ) : ℕ∞)) ⊆ {x} := fun z hz => by
      rw [mem_filter] at hz
      rw [mem_singleton]
      exact ((SimpleGraph.edist_eq_zero_iff).1 (le_antisymm (by exact_mod_cast hz.2) zero_le)).symm
    have := card_le_card this
    rw [card_singleton] at this
    simp only [pow_zero]; exact_mod_cast this
  | succ R ih =>
    have hsub : univ.filter (fun z => H.edist x z ≤ ((R + 1 : ℕ) : ℕ∞)) ⊆
        (univ.filter (fun z => H.edist x z ≤ (R : ℕ∞))).biUnion
          (fun y => insert y (H.neighborFinset y)) := by
      intro z hz
      rw [mem_filter] at hz
      rw [mem_biUnion]
      rcases pb_le_succ hz.2 with h | h
      · exact ⟨z, mem_filter.2 ⟨mem_univ _, h⟩, mem_insert_self _ _⟩
      · obtain ⟨p, hp, hpR⟩ := pb_par_ex (x := x) h
        exact ⟨p, mem_filter.2 ⟨mem_univ _, le_of_eq hpR⟩,
          mem_insert_of_mem ((H.mem_neighborFinset _ _).2 hp)⟩
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := univ.filter (fun z => H.edist x z ≤ (R : ℕ∞)))
      (t := fun y => insert y (H.neighborFinset y))
    have h3 : ∑ y ∈ univ.filter (fun z => H.edist x z ≤ (R : ℕ∞)),
        (insert y (H.neighborFinset y)).card ≤
        ∑ _y ∈ univ.filter (fun z => H.edist x z ≤ (R : ℕ∞)), (Δ + 1) :=
      sum_le_sum fun y _ => (card_insert_le _ _).trans
        (by rw [H.card_neighborFinset_eq_degree]; exact Nat.add_le_add_right (hdeg y) 1)
    rw [sum_const, smul_eq_mul] at h3
    have h4 : ((univ.filter (fun z => H.edist x z ≤ ((R + 1 : ℕ) : ℕ∞))).card : ℝ) ≤
        ((univ.filter (fun z => H.edist x z ≤ (R : ℕ∞))).card : ℝ) * ((Δ : ℝ) + 1) := by
      exact_mod_cast (h1.trans (h2.trans h3))
    calc _ ≤ ((univ.filter (fun z => H.edist x z ≤ (R : ℕ∞))).card : ℝ) * ((Δ : ℝ) + 1) := h4
      _ ≤ ((Δ : ℝ) + 1) ^ R * ((Δ : ℝ) + 1) := by gcongr
      _ = ((Δ : ℝ) + 1) ^ (R + 1) := by ring

/-- A path of distinct sites out of the centre of a tree ball is a geodesic. -/
theorem pb_path_dist {H : SimpleGraph V} {x : V} {D : ℕ} (hbt : BallTree H x D) (f : ℕ → V)
    (N : ℕ) (hN : N ≤ D) (h0 : f 0 = x) (hadj : ∀ t, t < N → H.Adj (f t) (f (t + 1)))
    (hinj : ∀ t, t ≤ N → ∀ t', t' ≤ N → f t = f t' → t = t') :
    ∀ t, t ≤ N → H.edist x (f t) = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htN
    rcases t with _ | t
    · rw [h0, SimpleGraph.edist_self]; rfl
    · have hprev := ih t (by omega) (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := pb_nbr_level (hadj t (by omega)) hprev
      rcases (by omega : u = t + 1 ∨ u = t ∨ u + 1 = t) with h | h | h
      · rw [hu, h]
      · exact (pb_no_level hbt (by omega) (hadj t (by omega)) hprev (by rw [hu, h])).elim
      · exfalso
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have hpp := ih s (by omega) (by omega)
        have heq := pb_par_uniq hbt (j := s) (by omega) hprev (hadj (s + 1) (by omega)).symm
          (hadj s (by omega)) (by rw [hu]; congr 1; omega) hpp
        have := hinj (s + 1 + 1) (by omega) s (by omega) heq
        omega

end glue

end CritFPTAS.SCClkSib.SM.PB
