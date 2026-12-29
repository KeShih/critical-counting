import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCAngC5T
import CritFPTAS.SCPositiveN_ext_dom

/-!
# PRESC-SIGN helper: the hard-core model on the rooted `d`-ary tree (sorry-free)

Private helper of `SCClkSibMajN_presc_tree_sign.lean` (design report `reports/SIBMAJ-design.md`
§4 PRESC-SIGN, §7.3). Source: prescribed.tex Lemma `treesigndrift` ("at available sites the forward
subtrees are separate with the specified cavity probabilities"; "every forward occupancy initially
equals `1/d`"). Contents:
* `Zf_union`, `occf_union`, `Zf_biUnion`: factorization over vertex sets with no edge between them;
* `sub W v` (descendants of `v` in `W`) and `occ_rec`: the forward occupancy of `v` is
  `parentOcc (a v)` of the forward occupancies of its `d` children;
* `occ_fixed`: with leaf activity `1/(d-1)` and `λ_c` elsewhere every forward occupancy is `1/d`;
* `ray_sum_le`: the averaging over rays, `Σ_g ∏_j w(x_j, g_j) ≤ B^M` when every row sum is `≤ B`.
AI work, not human-reviewed.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N
namespace TSAux

open Finset SimpleGraph

/-! ### Factorization over non-adjacent vertex sets -/

section fact

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No edge of `G` joins `P` and `Q`. -/
def NoAdj (G : SimpleGraph V) (P Q : Finset V) : Prop := ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y

theorem Zf_empty (b : V → ℝ) : SCGen.Zf G b ∅ = 1 := by
  unfold SCGen.Zf
  have : indepSets G (∅ : Finset V) = {∅} := by
    ext I
    rw [SCGen.op_mem_indepSets, mem_singleton, subset_empty]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun x hx => absurd hx (notMem_empty x)⟩
  rw [this, sum_singleton, prod_empty]

theorem sum_indep_union {P Q : Finset V} (hd : Disjoint P Q) (hn : NoAdj G P Q)
    (F : Finset V → ℝ) :
    ∑ K ∈ indepSets G (P ∪ Q), F K = ∑ I ∈ indepSets G P, ∑ J ∈ indepSets G Q, F (I ∪ J) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun K => (K ∩ P, K ∩ Q)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    rw [SCGen.op_mem_indepSets] at hK
    simp only [mem_product, SCGen.op_mem_indepSets]
    exact ⟨⟨inter_subset_right, fun x hx y hy =>
        hK.2 x (mem_of_mem_inter_left hx) y (mem_of_mem_inter_left hy)⟩,
      ⟨inter_subset_right, fun x hx y hy =>
        hK.2 x (mem_of_mem_inter_left hx) y (mem_of_mem_inter_left hy)⟩⟩
  · rintro ⟨I, J⟩ h
    simp only [mem_product, SCGen.op_mem_indepSets] at h ⊢
    obtain ⟨⟨hIP, hI⟩, ⟨hJQ, hJ⟩⟩ := h
    refine ⟨union_subset_union hIP hJQ, ?_⟩
    intro x hx y hy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact hI x hx y hy
    · exact hn x (hIP hx) y (hJQ hy)
    · exact fun h => hn y (hIP hy) x (hJQ hx) h.symm
    · exact hJ x hx y hy
  · intro K hK
    rw [SCGen.op_mem_indepSets] at hK
    simp only
    rw [← inter_union_distrib_left, inter_eq_left.2 hK.1]
  · rintro ⟨I, J⟩ h
    simp only [mem_product, SCGen.op_mem_indepSets] at h
    obtain ⟨⟨hIP, -⟩, ⟨hJQ, -⟩⟩ := h
    have h1 : (I ∪ J) ∩ P = I := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxP⟩
        · exact hx
        · exact absurd (hJQ hx) (Finset.disjoint_left.1 hd hxP)
      · intro hx; exact ⟨Or.inl hx, hIP hx⟩
    have h2 : (I ∪ J) ∩ Q = J := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxQ⟩
        · exact absurd (hIP hx) (Finset.disjoint_right.1 hd hxQ)
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hJQ hx⟩
    simp only [h1, h2]
  · intro K hK
    rw [SCGen.op_mem_indepSets] at hK
    simp only
    rw [← inter_union_distrib_left, inter_eq_left.2 hK.1]

/-- `Z(P ∪ Q) = Z(P) Z(Q)` without edges between `P` and `Q`. -/
theorem Zf_union {P Q : Finset V} (hd : Disjoint P Q) (hn : NoAdj G P Q) (b : V → ℝ) :
    SCGen.Zf G b (P ∪ Q) = SCGen.Zf G b P * SCGen.Zf G b Q := by
  unfold SCGen.Zf
  rw [sum_indep_union hd hn, sum_mul_sum]
  refine sum_congr rfl fun I hI => sum_congr rfl fun J hJ => ?_
  rw [SCGen.op_mem_indepSets] at hI hJ
  rw [prod_union (disjoint_of_subset_left hI.1 (disjoint_of_subset_right hJ.1 hd))]

/-- The occupancy of `j ∉ Q` does not see a non-adjacent part `Q`. -/
theorem occf_union {P Q : Finset V} (hd : Disjoint P Q) (hn : NoAdj G P Q) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) {j : V} (hj : j ∉ Q) :
    SCGen.occf G b (P ∪ Q) j = SCGen.occf G b P j := by
  have hZQ : SCGen.Zf G b Q ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb Q)).ne'
  rw [SCGen.occf_eq_sum, SCGen.occf_eq_sum, Zf_union hd hn, sum_indep_union hd hn]
  have : ∀ I ∈ indepSets G P, ∑ J ∈ indepSets G Q,
      (∏ u ∈ I ∪ J, b u) * (if j ∈ I ∪ J then (1 : ℝ) else 0) =
      ((∏ u ∈ I, b u) * if j ∈ I then 1 else 0) * SCGen.Zf G b Q := by
    intro I hI
    unfold SCGen.Zf
    rw [mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [SCGen.op_mem_indepSets] at hI hJ
    have hjJ : j ∉ J := fun h => hj (hJ.1 h)
    rw [prod_union (disjoint_of_subset_left hI.1 (disjoint_of_subset_right hJ.1 hd))]
    simp only [mem_union, hjJ, or_false]
    ring
  rw [sum_congr rfl this, ← sum_mul, mul_div_mul_right _ _ hZQ]

/-- `Z(⋃ P_i) = ∏ Z(P_i)` for pairwise disjoint, pairwise non-adjacent parts. -/
theorem Zf_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → Finset V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j))
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → NoAdj G (P i) (P j)) (b : V → ℝ) :
    SCGen.Zf G b (s.biUnion P) = ∏ i ∈ s, SCGen.Zf G b (P i) := by
  induction s using Finset.induction_on with
  | empty => rw [biUnion_empty, prod_empty, Zf_empty]
  | insert a s ha ih =>
    rw [biUnion_insert, prod_insert ha]
    have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j) := fun i hi j hj hij =>
      hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hn' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → NoAdj G (P i) (P j) := fun i hi j hj hij =>
      hn i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    rw [Zf_union, ih hd' hn']
    · rw [disjoint_biUnion_right]
      intro i hi
      exact hd a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun e => ha (e ▸ hi))
    · intro x hx y hy
      obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 hy
      exact hn a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun e => ha (e ▸ hi)) x hx y hyi

theorem noAdj_mono {P Q P' Q' : Finset V} (h : NoAdj G P Q) (hP : P' ⊆ P) (hQ : Q' ⊆ Q) :
    NoAdj G P' Q' := fun x hx y hy => h x (hP hx) y (hQ hy)

end fact

/-! ### Descendant sets in the rooted tree -/

section tree

variable {d H : ℕ}

/-- The descendants of `v` (including `v`) inside `W`. -/
def sub (W : Finset (DTree d H)) (v : DTree d H) : Finset (DTree d H) :=
  W.filter (fun w => v.1 <:+ w.1)

theorem mem_sub {W : Finset (DTree d H)} {v w : DTree d H} : w ∈ sub W v ↔ w ∈ W ∧ v.1 <:+ w.1 := by
  unfold sub; rw [mem_filter]

/-- An edge leaving the descendants of `x` is the edge from `x` to its parent. -/
theorem adj_out {u w x : DTree d H} (h : (dTreeG d H).Adj u w) (hu : x.1 <:+ u.1)
    (hw : ¬ x.1 <:+ w.1) : u = x ∧ w.1 = x.1.tail := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : u.1 = u.1.head h1 :: w.1 := by rw [← h2]; exact (List.cons_head_tail h1).symm
    rw [e, List.suffix_cons_iff] at hu
    rcases hu with hu | hu
    · refine ⟨Subtype.ext (e.trans hu.symm), ?_⟩
      rw [hu]; rfl
    · exact absurd hu hw
  · exfalso; apply hw
    have e : w.1 = w.1.head h1 :: u.1 := by rw [← h2]; exact (List.cons_head_tail h1).symm
    rw [e]; exact hu.trans (List.suffix_cons _ _)

theorem not_suffix_of_lt {l₁ l₂ : List (Fin d)} (h : l₂.length < l₁.length) : ¬ l₁ <:+ l₂ :=
  fun hs => absurd hs.length_le (by omega)

theorem dChild_val (v : DTree d H) (hv : v.1.length < H) (i : Fin d) :
    (dChild v hv i).1 = i :: v.1 := rfl

theorem self_mem_sub {W : Finset (DTree d H)} {v : DTree d H} (hv : v ∈ W) : v ∈ sub W v :=
  mem_sub.2 ⟨hv, List.suffix_refl _⟩

theorem sub_child_subset {W : Finset (DTree d H)} (v : DTree d H) (hv : v.1.length < H)
    (i : Fin d) : sub W (dChild v hv i) ⊆ (sub W v).erase v := by
  intro w hw
  rw [mem_sub, dChild_val] at hw
  rw [mem_erase, mem_sub]
  refine ⟨?_, hw.1, List.IsSuffix.trans (List.suffix_cons _ _) hw.2⟩
  rintro rfl
  exact not_suffix_of_lt (by simp) hw.2

theorem sub_erase_eq (W : Finset (DTree d H)) (v : DTree d H) (hv : v.1.length < H) :
    (sub W v).erase v = univ.biUnion (fun i => sub W (dChild v hv i)) := by
  ext w
  simp only [mem_biUnion, mem_univ, true_and]
  constructor
  · intro hw
    rw [mem_erase, mem_sub] at hw
    obtain ⟨hne, hwW, ⟨t, ht⟩⟩ := hw
    have ht0 : t ≠ [] := by
      rintro rfl
      exact hne (Subtype.ext (by simpa using ht.symm))
    refine ⟨t.getLast ht0, mem_sub.2 ⟨hwW, t.dropLast, ?_⟩⟩
    rw [dChild_val, ← ht]
    conv_rhs => rw [← List.dropLast_append_getLast ht0]
    simp
  · rintro ⟨i, hi⟩
    exact sub_child_subset v hv i hi

theorem sub_child_disj (W : Finset (DTree d H)) (v : DTree d H) (hv : v.1.length < H)
    {i j : Fin d} (hij : i ≠ j) : Disjoint (sub W (dChild v hv i)) (sub W (dChild v hv j)) := by
  rw [Finset.disjoint_left]
  intro w hi hj
  rw [mem_sub, dChild_val, List.suffix_iff_eq_drop] at hi hj
  apply hij
  have := hi.2.trans hj.2.symm
  exact (List.cons.inj this).1

theorem sub_child_noAdj (W : Finset (DTree d H)) (v : DTree d H) (hv : v.1.length < H)
    {i j : Fin d} (hij : i ≠ j) :
    NoAdj (dTreeG d H) (sub W (dChild v hv i)) (sub W (dChild v hv j)) := by
  intro u hu w hw huw
  have hwi : w ∉ sub W (dChild v hv i) := fun h =>
    Finset.disjoint_left.1 (sub_child_disj W v hv hij) h hw
  rw [mem_sub] at hu hw
  have hwi' : ¬ (dChild v hv i).1 <:+ w.1 := fun h => hwi (mem_sub.2 ⟨hw.1, h⟩)
  obtain ⟨-, e⟩ := adj_out huw hu.2 hwi'
  rw [dChild_val] at e
  simp only [List.tail_cons] at e
  have := hw.2
  rw [dChild_val, e] at this
  exact not_suffix_of_lt (by simp) this

theorem delN_sub_eq (W : Finset (DTree d H)) (v : DTree d H) (hv : v.1.length < H) :
    delN (dTreeG d H) (sub W v) v =
      univ.biUnion (fun i => (sub W (dChild v hv i)).erase (dChild v hv i)) := by
  ext w
  have key : delN (dTreeG d H) (sub W v) v = ((sub W v).erase v).filter
      (fun u => ¬ (dTreeG d H).Adj v u) := rfl
  rw [key, mem_filter, sub_erase_eq W v hv]
  simp only [mem_biUnion, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨⟨i, hi⟩, hna⟩
    refine ⟨i, ?_, hi⟩
    rintro rfl
    exact hna (Or.inr ⟨by simp [dChild_val], rfl⟩)
  · rintro ⟨i, hne, hi⟩
    refine ⟨⟨i, hi⟩, fun hadj => hne ?_⟩
    have hvi : ¬ (dChild v hv i).1 <:+ v.1 := not_suffix_of_lt (by simp [dChild_val])
    exact (adj_out hadj.symm (mem_sub.1 hi).2 hvi).1

/-- **The tree recursion** (prescribed.tex Lemma `treesigndrift`: "the forward subtrees are
separate with the specified cavity probabilities"): the forward occupancy of `v` is `parentOcc`
of the forward occupancies of its children. -/
theorem occ_rec {a : DTree d H → ℝ} (ha : ∀ v, 0 ≤ a v) (W : Finset (DTree d H))
    (v : DTree d H) (hv : v.1.length < H) (hvW : v ∈ W) :
    SCGen.occf (dTreeG d H) a (sub W v) v = parentOcc (a v)
      (fun i => SCGen.occf (dTreeG d H) a (sub W (dChild v hv i)) (dChild v hv i)) := by
  have hvS := self_mem_sub hvW
  have hZpos : ∀ T, 0 < SCGen.Zf (dTreeG d H) a T := fun T => lt_of_lt_of_le one_pos (SCGen.one_le_Zf ha T)
  have hdel := SCGen.Zf_delete (G := dTreeG d H) a hvS
  rw [SCGen.occf_self a hvS]
  have hE : SCGen.Zf (dTreeG d H) a ((sub W v).erase v) = ∏ i, SCGen.Zf (dTreeG d H) a (sub W (dChild v hv i)) := by
    rw [sub_erase_eq W v hv, Zf_biUnion]
    · exact fun i _ j _ hij => sub_child_disj W v hv hij
    · exact fun i _ j _ hij => sub_child_noAdj W v hv hij
  have hN : SCGen.Zf (dTreeG d H) a (delN (dTreeG d H) (sub W v) v) =
      ∏ i, SCGen.Zf (dTreeG d H) a ((sub W (dChild v hv i)).erase (dChild v hv i)) := by
    rw [delN_sub_eq W v hv, Zf_biUnion]
    · exact fun i _ j _ hij => disjoint_of_subset_left (erase_subset _ _)
        (disjoint_of_subset_right (erase_subset _ _) (sub_child_disj W v hv hij))
    · exact fun i _ j _ hij => noAdj_mono (sub_child_noAdj W v hv hij) (erase_subset _ _)
        (erase_subset _ _)
  have hvac : ∀ i, (1 - SCGen.occf (dTreeG d H) a (sub W (dChild v hv i)) (dChild v hv i))⁻¹ =
      SCGen.Zf (dTreeG d H) a (sub W (dChild v hv i)) /
        SCGen.Zf (dTreeG d H) a ((sub W (dChild v hv i)).erase (dChild v hv i)) := by
    intro i
    rw [SCPositive.ext_dom_one_sub_occf ha, SCGen.vacf, inv_div]
  unfold parentOcc
  simp only [hvac]
  rw [prod_div_distrib, hdel, hE, hN]
  have h1 : 0 < ∏ i, SCGen.Zf (dTreeG d H) a (sub W (dChild v hv i)) := prod_pos fun i _ => hZpos _
  have h2 : 0 < ∏ i, SCGen.Zf (dTreeG d H) a ((sub W (dChild v hv i)).erase (dChild v hv i)) :=
    prod_pos fun i _ => hZpos _
  have h3 := ha v
  field_simp

/-- Off `W` the forward occupancy vanishes. -/
theorem occ_notMem {a : DTree d H → ℝ} (W : Finset (DTree d H)) {v : DTree d H} (hvW : v ∉ W) :
    SCGen.occf (dTreeG d H) a (sub W v) v = 0 :=
  SCGen.occf_of_notMem a (fun h => hvW (mem_sub.1 h).1)

/-- At a leaf the forward set is the leaf itself. -/
theorem sub_leaf {W : Finset (DTree d H)} {v : DTree d H} (hv : v.1.length = H) (hvW : v ∈ W) :
    sub W v = {v} := by
  ext w
  rw [mem_sub, mem_singleton]
  constructor
  · rintro ⟨-, hs⟩
    have h1 := hs.length_le
    have h2 := w.2
    rw [List.suffix_iff_eq_drop] at hs
    apply Subtype.ext
    rw [hs, show w.1.length - v.1.length = 0 by omega, List.drop_zero]
  · rintro rfl; exact ⟨hvW, List.suffix_refl _⟩

/-- The occupancy of a single vertex is `a/(1+a)`. -/
theorem occf_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V → ℝ} (_ha : ∀ v, 0 ≤ a v) (v : V) :
    SCGen.occf G a {v} v = a v / (1 + a v) := by
  have hv : v ∈ ({v} : Finset V) := mem_singleton_self v
  have hdel := SCGen.Zf_delete (G := G) a hv
  have he : ({v} : Finset V).erase v = ∅ := by simp
  have hd : delN G {v} v = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro x hx
    exact (mem_erase.1 (mem_filter.1 hx).1).1 (mem_singleton.1 (mem_erase.1 (mem_filter.1 hx).1).2)
  rw [SCGen.occf_self a hv, hdel, he, hd, Zf_empty]
  ring

/-- The critical fixed point of `parentOcc`: `parentOcc λ_c (1/d, …, 1/d) = 1/d`. -/
theorem parentOcc_fixed {d : ℕ} (hd : 2 ≤ d) : parentOcc (lamc d) (fun _ : Fin d => 1 / (d : ℝ)) =
    1 / (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : (1 : ℝ) - 1 / d = qd d := by unfold qd; field_simp
  have hk := lamc_mul_qd_pow hd
  have hqp := qd_pos hd
  have hl := lamc_pos hd
  unfold parentOcc
  rw [prod_const, card_univ, Fintype.card_fin, hq, inv_pow]
  have hqd : 0 < qd d ^ d := pow_pos hqp d
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  have e : lamc d = 1 / ((d : ℝ) - 1) / qd d ^ d := by
    rw [← hk]; field_simp
  rw [e]
  have : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `1/(d-1) ≤ λ_c`. -/
theorem leaf_le_lamc {d : ℕ} (hd : 2 ≤ d) : 1 / ((d : ℝ) - 1) ≤ lamc d := by
  have hk := lamc_mul_qd_pow hd
  have hqp := qd_pos hd
  have hq1 := qd_lt_one hd
  have hl := lamc_pos hd
  have : qd d ^ d ≤ 1 := pow_le_one₀ hqp.le hq1.le
  rw [← hk]; nlinarith

/-- **Initial neutrality on the tree** (prescribed.tex: "Give all sites critical activity except for
the leaves, with activity `1/(d-1)`, so every forward occupancy initially equals `1/d`"). -/
theorem occ_fixed (hd : 2 ≤ d) (a : DTree d H → ℝ)
    (ha : ∀ v, a v = if v.1.length = H then 1 / ((d : ℝ) - 1) else lamc d) :
    ∀ v : DTree d H, SCGen.occf (dTreeG d H) a (sub univ v) v = 1 / (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : ∀ v, 0 ≤ a v := fun v => by
    rw [ha v]; split_ifs
    · have : (0 : ℝ) < d - 1 := by linarith
      positivity
    · exact (lamc_pos hd).le
  have key : ∀ m : ℕ, ∀ v : DTree d H, H - v.1.length = m →
      SCGen.occf (dTreeG d H) a (sub univ v) v = 1 / (d : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro v hm
      have hvH : v.1.length = H := by have := v.2; omega
      rw [sub_leaf hvH (mem_univ v), occf_singleton _ ha0, ha v, if_pos hvH]
      have : (d : ℝ) - 1 ≠ 0 := by linarith
      have : (d : ℝ) ≠ 0 := by linarith
      field_simp
      rw [sub_add_cancel]; exact div_self this
    | succ m ih =>
      intro v hm
      have hv : v.1.length < H := by omega
      rw [occ_rec ha0 univ v hv (mem_univ v)]
      have hc : ∀ i, SCGen.occf (dTreeG d H) a (sub univ (dChild v hv i)) (dChild v hv i) =
          1 / (d : ℝ) := fun i => ih _ (by rw [dChild_val, List.length_cons]; omega)
      simp only [hc]
      rw [ha v, if_neg (by omega)]
      exact parentOcc_fixed hd
  exact fun v => key _ v rfl

end tree

/-! ### Averaging over rays -/

section rays

variable {W : Type*} {d : ℕ}

/-- The path from `s` following the letters `f`. -/
def path (nxt : W → Fin d → W) (s : W) (f : ℕ → Fin d) : ℕ → W
  | 0 => s
  | j + 1 => nxt (path nxt s f j) (f j)

theorem path_succ' (nxt : W → Fin d → W) (s : W) (f : ℕ → Fin d) (j : ℕ) :
    path nxt s f (j + 1) = path nxt (nxt s (f 0)) (fun k => f (k + 1)) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [path] at ih ⊢; rw [ih]

/-- Extension of a finite letter word by a default letter. -/
def ext (z : Fin d) {M : ℕ} (g : Fin M → Fin d) : ℕ → Fin d := fun j =>
  if h : j < M then g ⟨j, h⟩ else z

theorem ext_cons_zero (z : Fin d) {M : ℕ} (i : Fin d) (g : Fin M → Fin d) :
    ext z (Fin.cons i g : Fin (M + 1) → Fin d) 0 = i := by
  simp [ext]

theorem ext_cons_succ (z : Fin d) {M : ℕ} (i : Fin d) (g : Fin M → Fin d) :
    (fun k => ext z (Fin.cons i g : Fin (M + 1) → Fin d) (k + 1)) = ext z g := by
  funext k
  unfold ext
  by_cases hk : k < M
  · rw [dif_pos (by omega), dif_pos hk]
    exact Fin.cons_succ (α := fun _ => Fin d) i g ⟨k, hk⟩
  · rw [dif_neg (by omega), dif_neg hk]

theorem sum_fun_succ {M : ℕ} (F : (Fin (M + 1) → Fin d) → ℝ) :
    ∑ g : Fin (M + 1) → Fin d, F g = ∑ i : Fin d, ∑ g : Fin M → Fin d, F (Fin.cons i g) := by
  rw [← (Fin.consEquiv (fun _ : Fin (M + 1) => Fin d)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Averaging over rays** (prescribed.tex Lemma `treesigndrift`: "averaging over rays gives at
most `e^{-2γ(n-1)s}`"): with nonnegative weights whose row sums are `≤ B`,
`Σ_g ∏_{j<M} w(x_j, g_j) ≤ B^M`. -/
theorem ray_sum_le (z : Fin d) (nxt : W → Fin d → W) (w : W → Fin d → ℝ)
    (hw : ∀ v i, 0 ≤ w v i) {B : ℝ} (hB : ∀ v, ∑ i, w v i ≤ B) :
    ∀ (M : ℕ) (s : W), ∑ g : Fin M → Fin d,
      ∏ j ∈ range M, w (path nxt s (ext z g) j) (ext z g j) ≤ B ^ M := by
  intro M
  induction M with
  | zero =>
    intro s
    simp
  | succ M ih =>
    intro s
    have hB0 : 0 ≤ B := le_trans (sum_nonneg fun i _ => hw s i) (hB s)
    rw [sum_fun_succ]
    have e : ∀ (i : Fin d) (g : Fin M → Fin d),
        ∏ j ∈ range (M + 1), w (path nxt s (ext z (Fin.cons i g : Fin (M + 1) → Fin d)) j)
          (ext z (Fin.cons i g : Fin (M + 1) → Fin d) j) =
        w s i * ∏ j ∈ range M, w (path nxt (nxt s i) (ext z g) j) (ext z g j) := by
      intro i g
      rw [prod_range_succ']
      have h0 : w (path nxt s (ext z (Fin.cons i g : Fin (M + 1) → Fin d)) 0)
          (ext z (Fin.cons i g : Fin (M + 1) → Fin d) 0) = w s i := by
        simp only [path, ext_cons_zero]
      rw [h0, mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [path_succ', ext_cons_zero, ext_cons_succ,
        show ext z (Fin.cons i g : Fin (M + 1) → Fin d) (j + 1) = ext z g j from
          congrFun (ext_cons_succ z i g) j]
    simp only [e, ← mul_sum]
    calc ∑ i, w s i * ∑ g : Fin M → Fin d, ∏ j ∈ range M, w (path nxt (nxt s i) (ext z g) j)
            (ext z g j)
        ≤ ∑ i, w s i * B ^ M := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hw s i)
      _ = (∑ i, w s i) * B ^ M := by rw [sum_mul]
      _ ≤ B * B ^ M := mul_le_mul_of_nonneg_right (hB s) (pow_nonneg hB0 M)
      _ = B ^ (M + 1) := by ring

end rays

end TSAux
end N
end SM
end SCClkSib
end CritFPTAS
