import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Disk
import CritFPTAS.CA1V2_P25_Masks

/-!
# CA-1 v2, P25 (`altAgy`). Trie prefix bounds, mask locality, and `TaylorRep` algebra

Provides the three core ingredients for proving `Masks.Inspects` with slope
`O(d * d ^ Lblk)` independent of `ρ`, `g`, `z`, and `x`:
1. `TrieBound`: `activePrefixes`, `extraPrefixes`, `blockShell`, `chainShell`, and
   `(D5.trie ∅ T ∅ h []).length ≤ (4 + (n + 1)) * (activePrefixes T).card + 1`.
2. `MaskLocality`: exact prefix-locality of `stoppedFn`, `isRegOf`, `shortAt`, `actT`,
   `promAt`, `cutAt`, `tf`, `D8.marks`, and `K4.k4case2` on `B ∈ (regRootsT0 L b T0).powerset`.
3. `TaylorRepAlgebra`: closure of `TaylorRep U S M F` under constants, monotonicity,
   addition, subtraction, negation, scalar multiplication, finite sums/products,
   inversion (`1 / G`), branching, and shift (`w * F`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Loc

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree
open CritFPTAS.CA1V2J.P25.altAgy.RowsBase
open CritFPTAS.CA1V2J.P25.altAgy.RowsBefore
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Disk

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! ## 1. Active prefixes, shells, and trie length bound -/

section TrieBound

/-- All prefixes (ancestors, inclusive) of a position `v`. -/
def anc {n : ℕ} (v : Pos n) : Finset (Pos n) := v.inits.toFinset

lemma mem_anc {n : ℕ} {u v : Pos n} : u ∈ anc v ↔ u <+: v := by
  simp [anc, List.mem_inits]

lemma self_mem_anc {n : ℕ} (v : Pos n) : v ∈ anc v := mem_anc.mpr List.prefix_rfl

lemma anc_subset_of_prefix {n : ℕ} {u v : Pos n} (h : u <+: v) : anc u ⊆ anc v := by
  intro w hw; exact mem_anc.mpr ((mem_anc.mp hw).trans h)

lemma card_anc_le {n : ℕ} (v : Pos n) : (anc v).card ≤ v.length + 1 := by
  unfold anc
  exact (List.toFinset_card_le _).trans (by simp)

/-- All prefixes of elements of `T`. -/
def activePrefixes {n : ℕ} (T : Finset (Pos n)) : Finset (Pos n) :=
  T.biUnion anc

lemma mem_activePrefixes {n : ℕ} {T : Finset (Pos n)} {u : Pos n} :
    u ∈ activePrefixes T ↔ ∃ z ∈ T, u <+: z := by
  simp [activePrefixes, mem_anc]

lemma subset_activePrefixes {n : ℕ} (T : Finset (Pos n)) : T ⊆ activePrefixes T :=
  fun z hz => mem_activePrefixes.mpr ⟨z, hz, List.prefix_rfl⟩

lemma activePrefixes_empty {n : ℕ} : activePrefixes (∅ : Finset (Pos n)) = ∅ := by
  simp [activePrefixes]

lemma activePrefixes_union {n : ℕ} (A B : Finset (Pos n)) :
    activePrefixes (A ∪ B) = activePrefixes A ∪ activePrefixes B := by
  simp [activePrefixes, union_biUnion]

lemma activePrefixes_mono {n : ℕ} {A B : Finset (Pos n)} (h : A ⊆ B) :
    activePrefixes A ⊆ activePrefixes B :=
  biUnion_subset_biUnion_of_subset_left anc h

lemma activePrefixes_anc {n : ℕ} (v : Pos n) : activePrefixes (anc v) = anc v := by
  ext u
  simp only [mem_activePrefixes, mem_anc]
  exact ⟨fun ⟨z, hz, huz⟩ => huz.trans hz, fun hu => ⟨u, hu, List.prefix_rfl⟩⟩

lemma activePrefixes_prefixClosed_union {n : ℕ} {A B : Finset (Pos n)}
    (hA : activePrefixes A ⊆ A) (hB : activePrefixes B ⊆ B) :
    activePrefixes (A ∪ B) ⊆ A ∪ B := by
  rw [activePrefixes_union]
  exact union_subset_union hA hB

/-- New prefixes contributed by `Δ` outside `activePrefixes S`. -/
def extraPrefixes {n : ℕ} (S Δ : Finset (Pos n)) : Finset (Pos n) :=
  activePrefixes Δ \ activePrefixes S

lemma activePrefixes_union_subset {n : ℕ} (S Δ : Finset (Pos n)) :
    activePrefixes (S ∪ Δ) ⊆ activePrefixes S ∪ extraPrefixes S Δ := by
  rw [activePrefixes_union]
  intro u hu
  rcases mem_union.mp hu with hS | hΔ
  · exact mem_union_left _ hS
  · by_cases h : u ∈ activePrefixes S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hΔ, h⟩)

lemma card_activePrefixes_union_le {n : ℕ} (S Δ : Finset (Pos n)) :
    (activePrefixes (S ∪ Δ)).card ≤ (activePrefixes S).card + (extraPrefixes S Δ).card :=
  (card_le_card (activePrefixes_union_subset S Δ)).trans (card_union_le _ _)

lemma extraPrefixes_empty {n : ℕ} (S : Finset (Pos n)) : extraPrefixes S ∅ = ∅ := by
  simp [extraPrefixes, activePrefixes_empty]

lemma extraPrefixes_union {n : ℕ} (S Δ₁ Δ₂ : Finset (Pos n)) :
    extraPrefixes S (Δ₁ ∪ Δ₂) = extraPrefixes S Δ₁ ∪ extraPrefixes S Δ₂ := by
  ext u; simp only [extraPrefixes, mem_sdiff, mem_union, activePrefixes_union]; tauto

lemma card_extraPrefixes_union_le {n : ℕ} (S Δ₁ Δ₂ : Finset (Pos n)) :
    (extraPrefixes S (Δ₁ ∪ Δ₂)).card ≤ (extraPrefixes S Δ₁).card + (extraPrefixes S Δ₂).card := by
  rw [extraPrefixes_union]; exact card_union_le _ _

lemma extraPrefixes_mono_left {n : ℕ} {S₁ S₂ : Finset (Pos n)} (h : S₁ ⊆ S₂) (Δ : Finset (Pos n)) :
    extraPrefixes S₂ Δ ⊆ extraPrefixes S₁ Δ :=
  sdiff_subset_sdiff Subset.rfl (activePrefixes_mono h)

lemma card_extraPrefixes_step_le {n : ℕ} (S S_step Δ : Finset (Pos n)) :
    (extraPrefixes S (S_step ∪ Δ)).card ≤
      (extraPrefixes S S_step).card + (extraPrefixes (S ∪ S_step) Δ).card := by
  have hsub : extraPrefixes S (S_step ∪ Δ) ⊆
      extraPrefixes S S_step ∪ extraPrefixes (S ∪ S_step) Δ := by
    intro u hu
    rw [extraPrefixes_union] at hu
    rcases mem_union.mp hu with h1 | h2
    · exact mem_union_left _ h1
    · rw [extraPrefixes, mem_sdiff] at h2
      by_cases hs : u ∈ activePrefixes S_step
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs, h2.2⟩)
      · refine mem_union_right _ (mem_sdiff.mpr ⟨h2.1, ?_⟩)
        rw [activePrefixes_union, mem_union]; push Not; exact ⟨h2.2, hs⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma subset_of_extraPrefixes_card_zero {n : ℕ} {S Δ : Finset (Pos n)}
    (hS : activePrefixes S ⊆ S) (h0 : (extraPrefixes S Δ).card = 0) : Δ ⊆ S := by
  have hemp : extraPrefixes S Δ = ∅ := card_eq_zero.mp h0
  intro z hz
  have h1 : z ∈ activePrefixes Δ := subset_activePrefixes Δ hz
  by_contra hnot
  have hnotA : z ∉ activePrefixes S := fun h => hnot (hS h)
  have : z ∈ extraPrefixes S Δ := mem_sdiff.mpr ⟨h1, hnotA⟩
  rw [hemp] at this
  exact notMem_empty z this

/-- Prefix-length characterization of `PTree.full L`. -/
lemma mem_nodes_full_iff {n : ℕ} : ∀ (L : ℕ) (t : Pos n),
    t ∈ SC.Proj.nodes (PTree.full L : PTree n) ↔ t.length < L
  | 0, t => by simp [PTree.full, SC.Proj.nodes]
  | L + 1, [] => by simp [PTree.full, SC.Proj.nodes]
  | L + 1, i :: t => by
      simp only [PTree.full, SC.Proj.nodes, mem_insert, mem_biUnion, mem_univ, mem_image,
        true_and, reduceCtorEq, false_or, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, u, hu, rfl, rfl⟩
        have := (mem_nodes_full_iff L u).mp hu; omega
      · intro h
        exact ⟨i, t, (mem_nodes_full_iff L t).mpr (by omega), rfl, rfl⟩

lemma mem_leaves_full_iff {n : ℕ} : ∀ (L : ℕ) (t : Pos n),
    t ∈ SC.Proj.leaves (PTree.full L : PTree n) ↔ t.length = L
  | 0, t => by simp [PTree.full, SC.Proj.leaves]
  | L + 1, [] => by simp [PTree.full, SC.Proj.leaves]
  | L + 1, i :: t => by
      simp only [PTree.full, SC.Proj.leaves, mem_biUnion, mem_univ, mem_image,
        true_and, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, u, hu, rfl, rfl⟩
        have := (mem_leaves_full_iff L u).mp hu; omega
      · intro h
        exact ⟨i, t, (mem_leaves_full_iff L t).mpr (by omega), rfl, rfl⟩

lemma mem_allPos_full_iff {n L : ℕ} {t : Pos n} :
    t ∈ SCShort.allPos (PTree.full L : PTree n) ↔ t.length ≤ L := by
  unfold SCShort.allPos
  rw [mem_union, mem_nodes_full_iff, mem_leaves_full_iff]
  omega

lemma card_allPos_full_le {n : ℕ} (hd : 2 ≤ n + 1) (L : ℕ) :
    (SCShort.allPos (PTree.full L : PTree n)).card ≤ 2 * (n + 1) ^ L := by
  unfold SCShort.allPos
  refine (card_union_le _ _).trans ?_
  have h1 := card_nodes_full_le hd L
  have h2 := card_leaves_full (n := n) L
  omega

/-- All positions at depth `≤ L` below `v`. -/
def blockShell (n L : ℕ) (v : Pos n) : Finset (Pos n) :=
  (SCShort.allPos (PTree.full L : PTree n)).image (fun t => v ++ t)

lemma card_blockShell_le {n : ℕ} (hd : 2 ≤ n + 1) (L : ℕ) (v : Pos n) :
    (blockShell n L v).card ≤ 2 * (n + 1) ^ L :=
  card_image_le.trans (card_allPos_full_le hd L)

lemma anc_append_subset_blockShell {n L : ℕ} (v s : Pos n) (hs : s.length ≤ L) :
    anc (v ++ s) ⊆ anc v ∪ blockShell n L v := by
  intro u hu
  rw [mem_anc] at hu
  by_cases hlen : u.length ≤ v.length
  · refine mem_union_left _ (mem_anc.mpr ?_)
    obtain ⟨w, hw⟩ := hu
    have htake := congrArg (List.take v.length) hw
    rw [List.take_left' rfl] at htake
    have hu_pre : u <+: (u ++ w).take v.length :=
      List.prefix_take_iff.mpr ⟨List.prefix_append u w, hlen⟩
    rwa [htake] at hu_pre
  · refine mem_union_right _ ?_
    obtain ⟨w, hw⟩ := hu
    have hv_pre : v <+: u := by
      have h1 : v <+: (u ++ w).take u.length :=
        List.prefix_take_iff.mpr ⟨hw ▸ List.prefix_append v s, by omega⟩
      rwa [List.take_left' rfl] at h1
    obtain ⟨t, rfl⟩ := hv_pre
    rw [List.append_assoc, List.append_cancel_left_eq] at hw
    have ht_len : t.length ≤ L := by
      have := congrArg List.length hw
      rw [List.length_append] at this; omega
    exact mem_image.mpr ⟨t, mem_allPos_full_iff.mpr ht_len, rfl⟩

lemma activePrefixes_anc_union_blockShell {n L : ℕ} (v : Pos n) :
    activePrefixes (anc v ∪ blockShell n L v) ⊆ anc v ∪ blockShell n L v := by
  intro u hu
  obtain ⟨z, hz, huz⟩ := mem_activePrefixes.mp hu
  rcases mem_union.mp hz with hzv | hzb
  · exact mem_union_left _ (mem_anc.mpr (huz.trans (mem_anc.mp hzv)))
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hzb
    exact anc_append_subset_blockShell v t (mem_allPos_full_iff.mp ht) (mem_anc.mpr huz)

lemma card_extraPrefixes_blockShell_le {n : ℕ} (hd : 2 ≤ n + 1) (L : ℕ) (v : Pos n) :
    (extraPrefixes (anc v) (blockShell n L v)).card ≤ 2 * (n + 1) ^ L := by
  have hsub : extraPrefixes (anc v) (blockShell n L v) ⊆ blockShell n L v := by
    intro u hu
    rw [extraPrefixes, mem_sdiff] at hu
    have h1 : u ∈ activePrefixes (anc v ∪ blockShell n L v) :=
      activePrefixes_mono subset_union_right hu.1
    rcases mem_union.mp (activePrefixes_anc_union_blockShell v h1) with hanc | hblk
    · exact absurd (subset_activePrefixes _ hanc) hu.2
    · exact hblk
  exact (card_le_card hsub).trans (card_blockShell_le hd L v)

/-- Prefix-closed union of `anc z` and all `blockShell`s along prefixes of `z`. -/
def chainShell (n L : ℕ) (z : Pos n) : Finset (Pos n) :=
  anc z ∪ (range (z.length + 1)).biUnion (fun k => blockShell n L (z.take k))

lemma anc_subset_chainShell {n L : ℕ} (z : Pos n) : anc z ⊆ chainShell n L z :=
  subset_union_left

lemma blockShell_take_subset_chainShell {n L : ℕ} (z : Pos n) {k : ℕ} (hk : k ≤ z.length) :
    blockShell n L (z.take k) ⊆ chainShell n L z := by
  unfold chainShell
  exact (subset_biUnion_of_mem (fun j => blockShell n L (z.take j))
    (mem_range.mpr (Nat.lt_succ_of_le hk))).trans subset_union_right

lemma activePrefixes_chainShell {n L : ℕ} (z : Pos n) :
    activePrefixes (chainShell n L z) ⊆ chainShell n L z := by
  intro u hu
  obtain ⟨w, hw, huw⟩ := mem_activePrefixes.mp hu
  rcases mem_union.mp hw with hwa | hwb
  · exact mem_union_left _ (mem_anc.mpr (huw.trans (mem_anc.mp hwa)))
  · obtain ⟨k, hk, hwk⟩ := mem_biUnion.mp hwb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hwk
    have hsub := anc_append_subset_blockShell (z.take k) t (mem_allPos_full_iff.mp ht)
      (mem_anc.mpr huw)
    rcases mem_union.mp hsub with h1 | h2
    · exact mem_union_left _ (mem_anc.mpr ((mem_anc.mp h1).trans (List.take_prefix k z)))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k, hk, h2⟩)

lemma card_activePrefixes_chainShell_le {n : ℕ} (hd : 2 ≤ n + 1) (L : ℕ) (z : Pos n) :
    (activePrefixes (chainShell n L z)).card ≤ (z.length + 1) * (2 * (n + 1) ^ L + 1) := by
  refine (card_le_card (activePrefixes_chainShell z)).trans ?_
  unfold chainShell
  refine (card_union_le _ _).trans ?_
  have h1 := card_anc_le z
  have h2 : ((range (z.length + 1)).biUnion (fun k => blockShell n L (z.take k))).card ≤
      (z.length + 1) * (2 * (n + 1) ^ L) := by
    calc _ ≤ ∑ k ∈ range (z.length + 1), (blockShell n L (z.take k)).card := card_biUnion_le
      _ ≤ ∑ _k ∈ range (z.length + 1), (2 * (n + 1) ^ L) :=
            sum_le_sum fun k _ => card_blockShell_le hd L _
      _ = (z.length + 1) * (2 * (n + 1) ^ L) := by simp
  calc (anc z).card + ((range (z.length + 1)).biUnion (fun k => blockShell n L (z.take k))).card
      ≤ (z.length + 1) + (z.length + 1) * (2 * (n + 1) ^ L) := Nat.add_le_add h1 h2
    _ = (z.length + 1) * (2 * (n + 1) ^ L + 1) := by ring

private lemma trie_length_le_below {n : ℕ} (T : Finset (Pos n)) :
    ∀ (h : ℕ) (v : Pos n),
      (D5.trie ∅ T ∅ h v).length ≤
        (4 + (n + 1)) * ((activePrefixes T).filter (fun u => v <+: u)).card + 1
  | 0, _ => by simp [D5.trie]
  | h + 1, v => by
      rw [D5.trie, empty_union]
      split_ifs with hne
      · obtain ⟨z, hz⟩ := hne
        rw [mem_filter] at hz
        have hv_mem : v ∈ (activePrefixes T).filter (fun u => v <+: u) :=
          mem_filter.mpr ⟨mem_activePrefixes.mpr ⟨z, hz.1, hz.2⟩, List.prefix_rfl⟩
        have hch_sub : (univ.biUnion fun j : Fin (n + 1) =>
            (activePrefixes T).filter (fun u => v ++ [j] <+: u)) ⊆
            ((activePrefixes T).filter (fun u => v <+: u)).erase v := by
          intro u hu
          obtain ⟨j, _, huj⟩ := mem_biUnion.mp hu
          rw [mem_filter] at huj
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨huj.1, (List.prefix_append v [j]).trans huj.2⟩⟩
          intro heq
          have hlen := huj.2.length_le
          rw [heq, List.length_append] at hlen; simp at hlen
        have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin (n + 1)))
            (fun j : Fin (n + 1) => (activePrefixes T).filter (fun u => v ++ [j] <+: u)) := by
          intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro u hui huj
          rw [mem_filter] at hui huj
          obtain ⟨wi, hwi⟩ := hui.2
          obtain ⟨wj, hwj⟩ := huj.2
          have heq := hwi.trans hwj.symm
          rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
          exact hij (List.cons.inj heq).1
        have hsum_card : (∑ j : Fin (n + 1),
            ((activePrefixes T).filter (fun u => v ++ [j] <+: u)).card) + 1 ≤
            ((activePrefixes T).filter (fun u => v <+: u)).card := by
          have h1 := card_le_card hch_sub
          rw [card_biUnion hdisj, card_erase_of_mem hv_mem] at h1
          have hpos : 1 ≤ ((activePrefixes T).filter (fun u => v <+: u)).card :=
            card_pos.mpr ⟨v, hv_mem⟩
          omega
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
        have hlist_sum : ((List.finRange (n + 1)).map fun j => (D5.trie ∅ T ∅ h (v ++ [j])).length).sum ≤
            ∑ j : Fin (n + 1), ((4 + (n + 1)) *
              ((activePrefixes T).filter (fun u => v ++ [j] <+: u)).card + 1) := by
          have hfin : ((List.finRange (n + 1)).map fun j => (D5.trie ∅ T ∅ h (v ++ [j])).length).sum =
              ∑ j : Fin (n + 1), (D5.trie ∅ T ∅ h (v ++ [j])).length := by
            rw [← Fin.sum_univ_def]
          rw [hfin]
          exact sum_le_sum fun j _ => trie_length_le_below T h (v ++ [j])
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at hlist_sum
        calc 4 + ((List.finRange (n + 1)).map fun j => (D5.trie ∅ T ∅ h (v ++ [j])).length).sum
            ≤ 4 + ((4 + (n + 1)) * ∑ j : Fin (n + 1),
                ((activePrefixes T).filter (fun u => v ++ [j] <+: u)).card + (n + 1)) := by omega
          _ = (4 + (n + 1)) * ((∑ j : Fin (n + 1),
                ((activePrefixes T).filter (fun u => v ++ [j] <+: u)).card) + 1) := by ring
          _ ≤ (4 + (n + 1)) * ((activePrefixes T).filter (fun u => v <+: u)).card :=
                Nat.mul_le_mul_left _ hsum_card
          _ ≤ _ := Nat.le_succ _
      · simp

/-- Master trie length bound in terms of `(activePrefixes T).card`. -/
theorem trie_length_le_activePrefixes {n : ℕ} (T : Finset (Pos n)) (h : ℕ) :
    (D5.trie ∅ T ∅ h []).length ≤ (4 + (n + 1)) * (activePrefixes T).card + 1 := by
  have h1 := trie_length_le_below T h []
  have hfilt : (activePrefixes T).filter (fun u => [] <+: u) = activePrefixes T := by
    ext u; simp
  rwa [hfilt] at h1

end TrieBound

/-! ## 2. Exact mask locality for `stoppedFn`, `isRegOf`, `shortAt`, `actT`, `D8.marks`, `k4case2` -/

section MaskLocality

lemma prefix_length_lt {α : Type*} {u v : List α} (h : u <+: v) (hne : u ≠ v) :
    u.length < v.length := by
  obtain ⟨w, rfl⟩ := h
  cases w with
  | nil => exact absurd (by simp) hne
  | cons _ _ => simp

lemma mem_nodes_iff_sub_node {n : ℕ} : ∀ (T : PTree n) (z : Pos n),
    z ∈ SC.Proj.nodes T ↔ ∃ c, T.sub z = some (.node c)
  | .leaf, [] => by simp [SC.Proj.nodes, PTree.sub]
  | .leaf, _ :: _ => by simp [SC.Proj.nodes, PTree.sub]
  | .node c, [] => by simp [SC.Proj.nodes, PTree.sub]
  | .node c, j :: z' => by
      simp only [SC.Proj.nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ,
        mem_image, true_and, List.cons.injEq, PTree.sub]
      rw [← mem_nodes_iff_sub_node (c j) z']
      exact ⟨fun ⟨_, _, hx, rfl, rfl⟩ => hx, fun h => ⟨j, z', h, rfl, rfl⟩⟩

lemma mem_leaves_iff_sub_leaf {n : ℕ} : ∀ (T : PTree n) (z : Pos n),
    z ∈ SC.Proj.leaves T ↔ T.sub z = some .leaf
  | .leaf, [] => by simp [SC.Proj.leaves, PTree.sub]
  | .leaf, _ :: _ => by simp [SC.Proj.leaves, PTree.sub]
  | .node c, [] => by simp [SC.Proj.leaves, PTree.sub]
  | .node c, j :: z' => by
      simp only [SC.Proj.leaves, mem_biUnion, mem_univ, mem_image, true_and, List.cons.injEq, PTree.sub]
      rw [← mem_leaves_iff_sub_leaf (c j) z']
      exact ⟨fun ⟨_, _, hx, rfl, rfl⟩ => hx, fun h => ⟨j, z', h, rfl, rfl⟩⟩

/-- Mask-driven stopped predicate `stoppedFn` at indicator weights `B ⊆ regRootsT0`. -/
def maskSp {n : ℕ} (L b : ℕ) (T0 : PTree n) (B : Finset (Pos n)) : Pos n → Bool :=
  SCShort.stoppedFn L b T0 (fun z => if z ∈ B then 1 else 0) (fun _ => 1)

lemma maskSp_eq_true_iff {n : ℕ} {L b : ℕ} {T0 : PTree n} {B : Finset (Pos n)}
    (hB : B ⊆ SCShort.regRootsT0 L b T0) (v : Pos n) :
    maskSp L b T0 B v = true ↔ v ∈ B ∧ ∀ u ∈ anc v, u ≠ v → u ∉ B := by
  unfold maskSp SCShort.stoppedFn SCShort.stopSet SCShort.isReached
  simp only [decide_eq_true_eq, mem_filter]
  constructor
  · rintro ⟨_, ⟨_, hreach⟩, hge⟩
    have hvB : v ∈ B := by by_contra h; rw [if_neg h] at hge; norm_num at hge
    refine ⟨hvB, fun u hu hne huB => ?_⟩
    have hlt := hreach u (hB huB) (mem_anc.mp hu) hne
    rw [if_pos huB] at hlt; linarith
  · rintro ⟨hvB, hno⟩
    refine ⟨hB hvB, ⟨hB hvB, fun u _ hpre hne => ?_⟩, by rw [if_pos hvB]⟩
    have hu_not : u ∉ B := hno u (mem_anc.mpr hpre) hne
    rw [if_neg hu_not]; norm_num

lemma maskSp_congr {n : ℕ} {L b : ℕ} {T0 : PTree n} {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    {v : Pos n} (heq : B₁ ∩ anc v = B₂ ∩ anc v) :
    maskSp L b T0 B₁ v = maskSp L b T0 B₂ v := by
  have hmem : ∀ u ∈ anc v, u ∈ B₁ ↔ u ∈ B₂ := fun u hu => by
    have := Finset.ext_iff.mp heq u
    simpa only [mem_inter, hu, and_true] using this
  apply Bool.eq_iff_iff.mpr
  rw [maskSp_eq_true_iff hB₁, maskSp_eq_true_iff hB₂, hmem v (self_mem_anc v)]
  exact and_congr_right fun _ => forall₂_congr fun u hu => imp_congr_right fun _ => not_congr (hmem u hu)

lemma mem_regRootsT0_iff {n : ℕ} (L b : ℕ) (T0 : PTree n) (v : Pos n) :
    v ∈ SCShort.regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  unfold SCShort.regRootsT0
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨p1, p2⟩, ⟨hp, h2⟩, h1⟩
    dsimp only at h1 h2; rw [← h1, ← h2]; exact hp
  · intro hv; exact ⟨(v, .regular), ⟨hv, rfl⟩, rfl⟩

lemma isRegOf_maskSp_iff {n : ℕ} {L b : ℕ} {T0 : PTree n} {B : Finset (Pos n)}
    (hB : B ⊆ SCShort.regRootsT0 L b T0) (v : Pos n) :
    isRegOf L b T0 (maskSp L b T0 B) v = true ↔
      v ∈ SCShort.regRootsT0 L b T0 ∧ Disjoint B (anc v) := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  rw [decide_eq_true_iff, mem_regRootsT0_iff]
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨⟨q1, q2⟩, ⟨hq_mem, hq_keep⟩, hmap⟩
    dsimp only at hmap
    by_cases hsp : maskSp L b T0 B q1 = true
    · rw [if_pos hsp] at hmap; cases (Prod.mk.inj hmap).2
    · rw [if_neg hsp] at hmap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap
      refine ⟨hq_mem, Finset.disjoint_left.mpr fun u huB huanc => ?_⟩
      -- Pick a shortest element of `B ∩ anc q1`.
      have hne_set : (B ∩ anc q1).Nonempty := ⟨u, mem_inter.mpr ⟨huB, huanc⟩⟩
      obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image (B ∩ anc q1) List.length hne_set
      obtain ⟨hu₀B, hu₀anc⟩ := mem_inter.mp hu₀
      have hsp_u₀ : maskSp L b T0 B u₀ = true := by
        rw [maskSp_eq_true_iff hB]
        refine ⟨hu₀B, fun w hw hne hwB => ?_⟩
        have hlt : w.length < u₀.length := prefix_length_lt (mem_anc.mp hw) hne
        have hle := hmin w (mem_inter.mpr ⟨hwB, mem_anc.mpr ((mem_anc.mp hw).trans (mem_anc.mp hu₀anc))⟩)
        omega
      by_cases heq : u₀ = q1
      · subst heq; exact hsp hsp_u₀
      · have hu₀_lay : (u₀, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
          (mem_regRootsT0_iff L b T0 u₀).mp (hB hu₀B)
        have hfalse := hq_keep (u₀, .regular) hu₀_lay
        simp [hsp_u₀, mem_anc.mp hu₀anc, heq] at hfalse
  · rintro ⟨hv_mem, hdisj⟩
    have hsp_v : maskSp L b T0 B v = false := by
      rw [Bool.eq_false_iff]
      intro h
      have hvB := ((maskSp_eq_true_iff hB v).mp h).1
      exact Finset.disjoint_left.mp hdisj hvB (self_mem_anc v)
    refine ⟨(v, .regular), ⟨hv_mem, ?_⟩, by simp [hsp_v]⟩
    intro r _ h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hrB := ((maskSp_eq_true_iff hB r.1).mp h.1.1).1
    exact Finset.disjoint_left.mp hdisj hrB (mem_anc.mpr h.1.2)

lemma isRegOf_maskSp_congr {n : ℕ} {L b : ℕ} {T0 : PTree n} {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    {v : Pos n} (heq : B₁ ∩ anc v = B₂ ∩ anc v) :
    isRegOf L b T0 (maskSp L b T0 B₁) v = isRegOf L b T0 (maskSp L b T0 B₂) v := by
  apply Bool.eq_iff_iff.mpr
  rw [isRegOf_maskSp_iff hB₁, isRegOf_maskSp_iff hB₂, Finset.disjoint_iff_inter_eq_empty,
    Finset.disjoint_iff_inter_eq_empty, heq]

private lemma mem_pathsLen {n : ℕ} : ∀ (L : ℕ) (p : Pos n),
    p ∈ SC.Phi.Layout2.pathsLen L ↔ p.length = L
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | L + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | L + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, List.mem_map,
        true_and, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (mem_pathsLen L q).mp hq; omega
      · intro h
        exact ⟨i, p, (mem_pathsLen L p).mpr (by omega), rfl, rfl⟩

private lemma layoutAux_no_desc_of_not_reg {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n) (v w : Pos n),
      L ∣ v.length → (v, PieceKind.regular) ∉ SC.Phi.Layout2.layoutAux L b f t →
      v <+: w → (w, PieceKind.regular) ∉ SC.Phi.Layout2.layoutAux L b f t
  | 0, t, v, w, _, hv, hvw, hw => by
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hw
      obtain ⟨rfl, hk⟩ := hw
      have hv0 : v = [] := List.prefix_nil.mp hvw
      subst hv0
      exact hv (by simp [SC.Phi.Layout2.layoutAux, hk])
  | f + 1, t, v, w, hdvd, hv, hvw, hw => by
      unfold SC.Phi.Layout2.layoutAux at hv hw
      split_ifs at hv hw with hcond
      · obtain ⟨m, hm⟩ := hdvd
        cases m with
        | zero =>
          have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hv0; exact hv (by simp)
        | succ m' =>
          have hv_len : v.length = L + L * m' := by rw [hm]; ring
          have hv_pos : 1 ≤ v.length := by rw [hv_len]; exact le_trans hL (Nat.le_add_right L (L * m'))
          have hw_ne : w ≠ [] := by
            intro h; rw [h] at hvw; have := hvw.length_le; rw [List.length_nil] at this; omega
          simp only [List.mem_cons, Prod.mk.injEq, hw_ne, false_and, false_or,
            List.mem_flatMap] at hw
          obtain ⟨p', hp', hmem⟩ := hw
          have hp'_len : p'.length = L := (mem_pathsLen L p').mp hp'
          cases hsub : t.sub p' with
          | none => simp [hsub] at hmem
          | some s =>
            rw [hsub] at hmem
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨⟨q, k⟩, hq, hpq, rfl⟩ := hmem
            dsimp only at hpq
            -- Since `v <+: p' ++ q` and `p'.length = L ≤ v.length`, `p' = v.take L`!
            have hp_eq : p' = v.take L := by
              obtain ⟨r, hr⟩ := hvw
              have h1 := congrArg (List.take L) (hpq.trans hr.symm)
              rw [List.take_left' hp'_len, List.take_append_of_le_length (by omega)] at h1
              exact h1
            have hv'_pre : v.drop L <+: q := by
              obtain ⟨r, hr⟩ := hvw
              have hsplit : p' ++ (v.drop L ++ r) = p' ++ q := by
                rw [← List.append_assoc, hp_eq, List.take_append_drop, hr, ← hpq, hp_eq]
              exact ⟨r, (List.append_cancel_left hsplit)⟩
            have hv'_not : (v.drop L, PieceKind.regular) ∉ SC.Phi.Layout2.layoutAux L b f s := by
              intro h
              apply hv
              refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p', hp', ?_⟩)
              rw [hsub]
              refine List.mem_map.mpr ⟨(v.drop L, .regular), h, ?_⟩
              simp [hp_eq]
            exact layoutAux_no_desc_of_not_reg hL f s (v.drop L) q ⟨m', by rw [List.length_drop]; omega⟩
              hv'_not hv'_pre hq
      · simp at hw

lemma no_regRoot_below_nonreg {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) {v w : Pos n}
    (hdvd : L ∣ v.length) (hv : v ∉ SCShort.regRootsT0 L b T0) (hvw : v <+: w) :
    w ∉ SCShort.regRootsT0 L b T0 := by
  rw [mem_regRootsT0_iff] at hv ⊢
  exact layoutAux_no_desc_of_not_reg hL T0.mx T0 v w hdvd hv hvw

/-- `w ∈ leaves (shortAt b T sp)` and `w ∈ nodes (shortAt b T sp)` depend only on `sp`
at strict prefixes of `w`. -/
lemma shortAt_shape_depends_strict {n : ℕ} (b : ℕ) :
    ∀ (w : Pos n) (T : PTree n) (sp₁ sp₂ : Pos n → Bool),
      (∀ u, u <+: w → u ≠ w → sp₁ u = sp₂ u) →
      ((shortAt b T sp₁).sub w = some .leaf ↔ (shortAt b T sp₂).sub w = some .leaf) ∧
      ((∃ c, (shortAt b T sp₁).sub w = some (.node c)) ↔
        (∃ c, (shortAt b T sp₂).sub w = some (.node c)))
  | [], .leaf, _, _, _ => by simp [shortAt]
  | [], .node c, sp₁, sp₂, _ => by
      have hnode : ∀ sp, ∃ ch, shortAt b (.node c) sp = .node ch := fun sp => by
        unfold shortAt; split_ifs
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨ch₁, h₁⟩ := hnode sp₁
      obtain ⟨ch₂, h₂⟩ := hnode sp₂
      simp [h₁, h₂]
  | j :: w', .leaf, _, _, _ => by simp [shortAt, PTree.sub]
  | j :: w', .node c, sp₁, sp₂, hsp => by
      have h0 : sp₁ [] = sp₂ [] := hsp [] (List.nil_prefix) (by simp)
      unfold shortAt
      rw [h0]
      split_ifs
      · exact ⟨Iff.rfl, Iff.rfl⟩
      · simp only [PTree.sub]
        exact shortAt_shape_depends_strict b w' (c j) (fun δ => sp₁ (j :: δ))
          (fun δ => sp₂ (j :: δ)) (fun u hu hne =>
            hsp (j :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩) (by simpa using hne))

private lemma shortAt_sub_eq_of_stopped_prefix {n : ℕ} (b : ℕ) :
    ∀ (v : Pos n) (T : PTree n) (sp₁ sp₂ : Pos n → Bool),
      (∀ u, u <+: v → sp₁ u = sp₂ u) →
      (∃ u, u <+: v ∧ sp₁ u = true) →
      (shortAt b T sp₁).sub v = (shortAt b T sp₂).sub v
  | [], .leaf, _, _, _, _ => by simp [shortAt]
  | [], .node c, sp₁, sp₂, hsp, ⟨u, hu, htr⟩ => by
      have hu0 : u = [] := List.prefix_nil.mp hu
      subst hu0
      have h0 : sp₁ [] = sp₂ [] := hsp [] List.prefix_rfl
      simp [shortAt, htr, ← h0]
  | j :: v', .leaf, _, _, _, _ => by simp [shortAt, PTree.sub]
  | j :: v', .node c, sp₁, sp₂, hsp, ⟨u, hu, htr⟩ => by
      have h0 : sp₁ [] = sp₂ [] := hsp [] List.nil_prefix
      unfold shortAt
      rw [h0]
      split_ifs with hnil
      · rfl
      · simp only [PTree.sub]
        cases u with
        | nil => rw [h0] at htr; exact absurd htr hnil
        | cons i u' =>
          have hij : i = j := (List.cons_prefix_cons.mp hu).1
          subst hij
          exact shortAt_sub_eq_of_stopped_prefix b v' (c i) (fun δ => sp₁ (i :: δ))
            (fun δ => sp₂ (i :: δ))
            (fun w hw => hsp (i :: w) (List.cons_prefix_cons.mpr ⟨rfl, hw⟩))
            ⟨u', (List.cons_prefix_cons.mp hu).2, htr⟩

private lemma shortAt_false_eq {n : ℕ} (b : ℕ) : ∀ (T : PTree n) (sp : Pos n → Bool),
    (∀ u, sp u = false) → shortAt b T sp = T
  | .leaf, _, _ => rfl
  | .node c, sp, hsp => by
      unfold shortAt
      rw [if_neg (by simp [hsp []])]
      congr 1; funext i
      exact shortAt_false_eq b (c i) (fun δ => sp (i :: δ)) (fun δ => hsp (i :: δ))

private lemma shortAt_sub_eq_of_all_false {n : ℕ} (b : ℕ) :
    ∀ (v : Pos n) (T : PTree n) (sp : Pos n → Bool),
      (∀ u, u <+: v → sp u = false) → (∀ δ, sp (v ++ δ) = false) →
      (shortAt b T sp).sub v = T.sub v
  | [], T, sp, _, hbelow => by
      simp only [PTree.sub]
      rw [shortAt_false_eq b T sp (fun u => hbelow u)]
  | j :: v', .leaf, _, _, _ => by simp [shortAt, PTree.sub]
  | j :: v', .node c, sp, hpre, hbelow => by
      unfold shortAt
      rw [if_neg (by simp [hpre [] List.nil_prefix])]
      simp only [PTree.sub]
      exact shortAt_sub_eq_of_all_false b v' (c j) (fun δ => sp (j :: δ))
        (fun u hu => hpre (j :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩))
        (fun δ => hbelow δ)

lemma shortAt_sub_eq_of_isRegOf_false {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    {v : Pos n} (hdvd : L ∣ v.length) (heq : B₁ ∩ anc v = B₂ ∩ anc v)
    (hnr : isRegOf L b T0 (maskSp L b T0 B₁) v = false) :
    (shortAt b T0 (maskSp L b T0 B₁)).sub v = (shortAt b T0 (maskSp L b T0 B₂)).sub v := by
  have hsp_pre : ∀ u, u <+: v → maskSp L b T0 B₁ u = maskSp L b T0 B₂ u := fun u hu => by
    apply maskSp_congr hB₁ hB₂
    have hsub := anc_subset_of_prefix hu
    ext w
    simp only [mem_inter]
    constructor
    · rintro ⟨hw1, hwu⟩
      have := Finset.ext_iff.mp heq w
      simp only [mem_inter, hsub hwu, and_true] at this
      exact ⟨this.mp hw1, hwu⟩
    · rintro ⟨hw2, hwu⟩
      have := Finset.ext_iff.mp heq w
      simp only [mem_inter, hsub hwu, and_true] at this
      exact ⟨this.mpr hw2, hwu⟩
  by_cases hex : ∃ u, u <+: v ∧ maskSp L b T0 B₁ u = true
  · exact shortAt_sub_eq_of_stopped_prefix b v T0 _ _ hsp_pre hex
  · push Not at hex
    have hsp1_pre : ∀ u, u <+: v → maskSp L b T0 B₁ u = false :=
      fun u hu => Bool.eq_false_iff.mpr (hex u hu)
    have hsp2_pre : ∀ u, u <+: v → maskSp L b T0 B₂ u = false :=
      fun u hu => (hsp_pre u hu).symm.trans (hsp1_pre u hu)
    have hdisj1 : Disjoint B₁ (anc v) := by
      rw [Finset.disjoint_left]
      intro u huB huanc
      have hne : (B₁ ∩ anc v).Nonempty := ⟨u, mem_inter.mpr ⟨huB, huanc⟩⟩
      obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image (B₁ ∩ anc v) List.length hne
      obtain ⟨hu₀B, hu₀anc⟩ := mem_inter.mp hu₀
      have htr : maskSp L b T0 B₁ u₀ = true := by
        rw [maskSp_eq_true_iff hB₁]
        refine ⟨hu₀B, fun w hw hne' hwB => ?_⟩
        have hlt := prefix_length_lt (mem_anc.mp hw) hne'
        have hle := hmin w (mem_inter.mpr ⟨hwB, mem_anc.mpr ((mem_anc.mp hw).trans (mem_anc.mp hu₀anc))⟩)
        omega
      exact hex u₀ (mem_anc.mp hu₀anc) htr
    have hv_not : v ∉ SCShort.regRootsT0 L b T0 := by
      intro hv
      have hreg : isRegOf L b T0 (maskSp L b T0 B₁) v = true :=
        (isRegOf_maskSp_iff hB₁ v).mpr ⟨hv, hdisj1⟩
      rw [hreg] at hnr; cases hnr
    have hbelow1 : ∀ δ, maskSp L b T0 B₁ (v ++ δ) = false := fun δ => by
      rw [Bool.eq_false_iff]; intro h
      have hmem := hB₁ ((maskSp_eq_true_iff hB₁ _).mp h).1
      exact no_regRoot_below_nonreg hL T0 hdvd hv_not (List.prefix_append v δ) hmem
    have hbelow2 : ∀ δ, maskSp L b T0 B₂ (v ++ δ) = false := fun δ => by
      rw [Bool.eq_false_iff]; intro h
      have hmem := hB₂ ((maskSp_eq_true_iff hB₂ _).mp h).1
      exact no_regRoot_below_nonreg hL T0 hdvd hv_not (List.prefix_append v δ) hmem
    rw [shortAt_sub_eq_of_all_false b v T0 _ hsp1_pre hbelow1,
      shortAt_sub_eq_of_all_false b v T0 _ hsp2_pre hbelow2]

private lemma promAt_sub_congr {n : ℕ} :
    ∀ (v : Pos n) (T₁ T₂ : PTree n) (st : Pos n → Bool),
      T₁.sub v = T₂.sub v →
      (∀ u, u <+: v → u ≠ v → ∀ i : Fin (n + 1),
        (T₁.sub (u ++ [i]) = some .leaf ↔ T₂.sub (u ++ [i]) = some .leaf)) →
      (promAt T₁ st).sub v = (promAt T₂ st).sub v
  | [], T₁, T₂, st, hsub, _ => by
      simp only [PTree.sub] at hsub ⊢; cases hsub; rfl
  | j :: v', .leaf, .leaf, _, _, _ => by simp [promAt, PTree.sub]
  | j :: v', .leaf, .node c₂, _, hsub, hleaf => by
      -- Since `sub (j :: v') = none`, either `c₂ j` has `sub v' = none`, or we handle generally!
      simp only [PTree.sub] at hsub
      unfold promAt
      split_ifs
      · simp [PTree.sub]
      · simp only [PTree.sub]
        have hnone : ∀ (t : PTree n) (st' : Pos n → Bool) (w : Pos n),
            t.sub w = none → (promAt t st').sub w = none := by
          intro t; induction t with
          | leaf => intro _ w hw; cases w <;> simp [promAt, PTree.sub] at hw ⊢
          | node ch ih =>
            intro st' w hw
            unfold promAt; split_ifs
            · cases w <;> simp [PTree.sub] at hw ⊢
            · cases w with
              | nil => simp [PTree.sub] at hw
              | cons k w' => simp only [PTree.sub] at hw ⊢; exact ih k _ w' hw
        rw [hnone (c₂ j) _ v' hsub.symm]
  | j :: v', .node c₁, .leaf, _, hsub, _ => by
      simp only [PTree.sub] at hsub
      unfold promAt
      split_ifs
      · simp [PTree.sub]
      · simp only [PTree.sub]
        have hnone : ∀ (t : PTree n) (st' : Pos n → Bool) (w : Pos n),
            t.sub w = none → (promAt t st').sub w = none := by
          intro t; induction t with
          | leaf => intro _ w hw; cases w <;> simp [promAt, PTree.sub] at hw ⊢
          | node ch ih =>
            intro st' w hw
            unfold promAt; split_ifs
            · cases w <;> simp [PTree.sub] at hw ⊢
            · cases w with
              | nil => simp [PTree.sub] at hw
              | cons k w' => simp only [PTree.sub] at hw ⊢; exact ih k _ w' hw
        rw [hnone (c₁ j) _ v' hsub]
  | j :: v', .node c₁, .node c₂, st, hsub, hleaf => by
      have hroot : (∃ i, isLeaf (c₁ i) = true ∧ st [i] = true) ↔
          (∃ i, isLeaf (c₂ i) = true ∧ st [i] = true) := by
        refine exists_congr fun i => and_congr_left fun _ => ?_
        have hi := hleaf [] List.nil_prefix (by simp) i
        simp only [List.nil_append, PTree.sub] at hi
        have h1 : isLeaf (c₁ i) = true ↔ c₁ i = .leaf := by cases c₁ i <;> simp [isLeaf]
        have h2 : isLeaf (c₂ i) = true ↔ c₂ i = .leaf := by cases c₂ i <;> simp [isLeaf]
        rw [h1, h2]
        simpa using hi
      unfold promAt
      by_cases h1 : ∃ i, isLeaf (c₁ i) = true ∧ st [i] = true
      · rw [if_pos h1, if_pos (hroot.mp h1)]
      · rw [if_neg h1, if_neg (mt hroot.mpr h1)]
        simp only [PTree.sub] at hsub ⊢
        exact promAt_sub_congr v' (c₁ j) (c₂ j) (fun δ => st (j :: δ)) hsub
          (fun u hu hne i => by
            simpa only [List.cons_append, PTree.sub] using
              hleaf (j :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩) (by simpa using hne) i)

lemma actT_sub_eq_of_isRegOf_false {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    (st : Pos n → Bool) {v : Pos n} (hdvd : L ∣ v.length) (heq : B₁ ∩ anc v = B₂ ∩ anc v)
    (hnr : isRegOf L b T0 (maskSp L b T0 B₁) v = false) :
    (actT b T0 (maskSp L b T0 B₁) st).sub v = (actT b T0 (maskSp L b T0 B₂) st).sub v := by
  refine promAt_sub_congr v _ _ st (shortAt_sub_eq_of_isRegOf_false hL hB₁ hB₂ hdvd heq hnr) ?_
  intro u hu _ i
  refine (shortAt_shape_depends_strict b (u ++ [i]) T0 _ _ ?_).1
  intro w hw hne
  have hwv : w <+: v := by
    have hwu : w <+: u := by
      have hlen : w.length ≤ u.length := by
        have := prefix_length_lt hw hne; simp at this; omega
      have h1 : w <+: (u ++ [i]).take u.length :=
        List.prefix_take_iff.mpr ⟨hw, hlen⟩
      rwa [List.take_left' rfl] at h1
    exact hwu.trans hu
  apply maskSp_congr hB₁ hB₂
  have hsub := anc_subset_of_prefix hwv
  ext q; simp only [mem_inter]
  constructor
  · rintro ⟨hq1, hqw⟩
    have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqw, and_true] at this
    exact ⟨this.mp hq1, hqw⟩
  · rintro ⟨hq2, hqw⟩
    have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqw, and_true] at this
    exact ⟨this.mpr hq2, hqw⟩

private lemma promAt_mem_nodes_congr {n : ℕ} :
    ∀ (z : Pos n) (T₁ T₂ : PTree n) (st : Pos n → Bool),
      ((∃ c, T₁.sub z = some (.node c)) ↔ (∃ c, T₂.sub z = some (.node c))) →
      (∀ u, u <+: z → ∀ i : Fin (n + 1),
        (T₁.sub (u ++ [i]) = some .leaf ↔ T₂.sub (u ++ [i]) = some .leaf)) →
      (z ∈ SC.Proj.nodes (promAt T₁ st) ↔ z ∈ SC.Proj.nodes (promAt T₂ st))
  | [], .leaf, .leaf, _, _, _ => Iff.rfl
  | [], .leaf, .node _, _, hnode, _ => by simp [PTree.sub] at hnode
  | [], .node _, .leaf, _, hnode, _ => by simp [PTree.sub] at hnode
  | [], .node c₁, .node c₂, st, _, hleaf => by
      have hroot : (∃ i, isLeaf (c₁ i) = true ∧ st [i] = true) ↔
          (∃ i, isLeaf (c₂ i) = true ∧ st [i] = true) := by
        refine exists_congr fun i => and_congr_left fun _ => ?_
        have hi := hleaf [] List.nil_prefix i
        simp only [List.nil_append, PTree.sub] at hi
        have h1 : isLeaf (c₁ i) = true ↔ c₁ i = .leaf := by cases c₁ i <;> simp [isLeaf]
        have h2 : isLeaf (c₂ i) = true ↔ c₂ i = .leaf := by cases c₂ i <;> simp [isLeaf]
        rw [h1, h2]; simpa using hi
      unfold promAt
      by_cases h1 : ∃ i, isLeaf (c₁ i) = true ∧ st [i] = true
      · rw [if_pos h1, if_pos (hroot.mp h1)]
      · rw [if_neg h1, if_neg (mt hroot.mpr h1)]; simp [SC.Proj.nodes]
  | j :: z', .leaf, .leaf, _, _, _ => Iff.rfl
  | j :: z', .leaf, .node c₂, st, hnode, _ => by
      simp only [PTree.sub, reduceCtorEq, exists_false, false_iff, not_exists] at hnode
      have hnot : j :: z' ∉ SC.Proj.nodes (promAt (.node c₂) st) := by
        intro hm
        have hsub : ∃ c, (promAt (.node c₂) st).sub (j :: z') = some (.node c) :=
          (mem_nodes_iff_sub_node _ _).mp hm
        unfold promAt at hsub
        split_ifs at hsub
        · simp [PTree.sub] at hsub
        · simp only [PTree.sub] at hsub
          obtain ⟨c, hc⟩ := hsub
          have hlift : ∀ (t : PTree n) (st' : Pos n → Bool) (w : Pos n) (c' : Fin (n + 1) → PTree n),
              (promAt t st').sub w = some (.node c') → ∃ c'', t.sub w = some (.node c'') := by
            intro t; induction t with
            | leaf => intro _ w _ hw; cases w <;> simp [promAt, PTree.sub] at hw
            | node ch ih =>
              intro st' w c' hw
              unfold promAt at hw; split_ifs at hw
              · cases w <;> simp [PTree.sub] at hw
              · cases w with
                | nil => exact ⟨ch, rfl⟩
                | cons k w' => simp only [PTree.sub] at hw ⊢; exact ih k _ w' c' hw
          obtain ⟨c'', hc''⟩ := hlift (c₂ j) _ z' c hc
          exact hnode c'' hc''
      exact iff_of_false (by simp [promAt, SC.Proj.nodes]) hnot
  | j :: z', .node c₁, .leaf, st, hnode, _ => by
      simp only [PTree.sub, reduceCtorEq, exists_false, iff_false, not_exists] at hnode
      have hnot : j :: z' ∉ SC.Proj.nodes (promAt (.node c₁) st) := by
        intro hm
        have hsub := (mem_nodes_iff_sub_node _ _).mp hm
        unfold promAt at hsub
        split_ifs at hsub
        · simp [PTree.sub] at hsub
        · simp only [PTree.sub] at hsub
          obtain ⟨c, hc⟩ := hsub
          have hlift : ∀ (t : PTree n) (st' : Pos n → Bool) (w : Pos n) (c' : Fin (n + 1) → PTree n),
              (promAt t st').sub w = some (.node c') → ∃ c'', t.sub w = some (.node c'') := by
            intro t; induction t with
            | leaf => intro _ w _ hw; cases w <;> simp [promAt, PTree.sub] at hw
            | node ch ih =>
              intro st' w c' hw
              unfold promAt at hw; split_ifs at hw
              · cases w <;> simp [PTree.sub] at hw
              · cases w with
                | nil => exact ⟨ch, rfl⟩
                | cons k w' => simp only [PTree.sub] at hw ⊢; exact ih k _ w' c' hw
          obtain ⟨c'', hc''⟩ := hlift (c₁ j) _ z' c hc
          exact hnode c'' hc''
      exact iff_of_false hnot (by simp [promAt, SC.Proj.nodes])
  | j :: z', .node c₁, .node c₂, st, hnode, hleaf => by
      have hroot : (∃ i, isLeaf (c₁ i) = true ∧ st [i] = true) ↔
          (∃ i, isLeaf (c₂ i) = true ∧ st [i] = true) := by
        refine exists_congr fun i => and_congr_left fun _ => ?_
        have hi := hleaf [] List.nil_prefix i
        simp only [List.nil_append, PTree.sub] at hi
        have h1 : isLeaf (c₁ i) = true ↔ c₁ i = .leaf := by cases c₁ i <;> simp [isLeaf]
        have h2 : isLeaf (c₂ i) = true ↔ c₂ i = .leaf := by cases c₂ i <;> simp [isLeaf]
        rw [h1, h2]; simpa using hi
      unfold promAt
      by_cases h1 : ∃ i, isLeaf (c₁ i) = true ∧ st [i] = true
      · rw [if_pos h1, if_pos (hroot.mp h1)]
      · rw [if_neg h1, if_neg (mt hroot.mpr h1)]
        simp only [SC.Proj.nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ,
          mem_image, true_and, List.cons.injEq]
        have h1' : (∃ a, ∃ x ∈ SC.Proj.nodes (promAt (c₁ a) fun δ => st (a :: δ)), a = j ∧ x = z') ↔
            z' ∈ SC.Proj.nodes (promAt (c₁ j) fun δ => st (j :: δ)) := by
          constructor
          · rintro ⟨_, _, hx, rfl, rfl⟩; exact hx
          · intro h; exact ⟨j, z', h, rfl, rfl⟩
        have h2' : (∃ a, ∃ x ∈ SC.Proj.nodes (promAt (c₂ a) fun δ => st (a :: δ)), a = j ∧ x = z') ↔
            z' ∈ SC.Proj.nodes (promAt (c₂ j) fun δ => st (j :: δ)) := by
          constructor
          · rintro ⟨_, _, hx, rfl, rfl⟩; exact hx
          · intro h; exact ⟨j, z', h, rfl, rfl⟩
        rw [h1', h2']
        simp only [PTree.sub] at hnode
        exact promAt_mem_nodes_congr z' (c₁ j) (c₂ j) (fun δ => st (j :: δ)) hnode
          (fun u hu i => by
            simpa only [List.cons_append, PTree.sub] using
              hleaf (j :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩) i)

lemma actT_mem_nodes_congr {n : ℕ} {L b : ℕ} {T0 : PTree n} {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    (st : Pos n → Bool) {z : Pos n} (heq : B₁ ∩ anc z = B₂ ∩ anc z) :
    z ∈ SC.Proj.nodes (actT b T0 (maskSp L b T0 B₁) st) ↔
      z ∈ SC.Proj.nodes (actT b T0 (maskSp L b T0 B₂) st) := by
  have hsp_pre : ∀ w, w <+: z → maskSp L b T0 B₁ w = maskSp L b T0 B₂ w := fun w hw => by
    apply maskSp_congr hB₁ hB₂
    have hsub := anc_subset_of_prefix hw
    ext q; simp only [mem_inter]
    constructor
    · rintro ⟨hq1, hqw⟩
      have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqw, and_true] at this
      exact ⟨this.mp hq1, hqw⟩
    · rintro ⟨hq2, hqw⟩
      have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqw, and_true] at this
      exact ⟨this.mpr hq2, hqw⟩
  refine promAt_mem_nodes_congr z _ _ st
    ((shortAt_shape_depends_strict b z T0 _ _ (fun u hu _ => hsp_pre u hu)).2) ?_
  intro u hu i
  refine (shortAt_shape_depends_strict b (u ++ [i]) T0 _ _ ?_).1
  intro w hw hne
  have hwu : w <+: u := by
    have hlen : w.length ≤ u.length := by
      have := prefix_length_lt hw hne; simp at this; omega
    have h1 : w <+: (u ++ [i]).take u.length := List.prefix_take_iff.mpr ⟨hw, hlen⟩
    rwa [List.take_left' rfl] at h1
  exact hsp_pre w (hwu.trans hu)

lemma shortAt_mem_nodes_congr {n : ℕ} {L b : ℕ} {T0 : PTree n} {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    {z : Pos n} (heq : B₁ ∩ anc z = B₂ ∩ anc z) :
    z ∈ SC.Proj.nodes (shortAt b T0 (maskSp L b T0 B₁)) ↔
      z ∈ SC.Proj.nodes (shortAt b T0 (maskSp L b T0 B₂)) := by
  rw [mem_nodes_iff_sub_node, mem_nodes_iff_sub_node]
  refine (shortAt_shape_depends_strict b z T0 _ _ fun u hu _ => ?_).2
  apply maskSp_congr hB₁ hB₂
  have hsub := anc_subset_of_prefix hu
  ext q; simp only [mem_inter]
  constructor
  · rintro ⟨hq1, hqu⟩
    have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqu, and_true] at this
    exact ⟨this.mp hq1, hqu⟩
  · rintro ⟨hq2, hqu⟩
    have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqu, and_true] at this
    exact ⟨this.mpr hq2, hqu⟩

lemma shortAt_mem_leaves_congr {n : ℕ} {L b : ℕ} {T0 : PTree n} {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    {w : Pos n} (heq : ∀ u, u <+: w → u ≠ w → (u ∈ B₁ ↔ u ∈ B₂)) :
    w ∈ SC.Proj.leaves (shortAt b T0 (maskSp L b T0 B₁)) ↔
      w ∈ SC.Proj.leaves (shortAt b T0 (maskSp L b T0 B₂)) := by
  rw [mem_leaves_iff_sub_leaf, mem_leaves_iff_sub_leaf]
  refine (shortAt_shape_depends_strict b w T0 _ _ fun u hu hne => ?_).1
  apply maskSp_congr hB₁ hB₂
  ext q; simp only [mem_inter]
  constructor
  · rintro ⟨hq1, hqu⟩
    have hqw : q <+: w := (mem_anc.mp hqu).trans hu
    have hqne : q ≠ w := fun h => hne (List.IsPrefix.eq_of_length hu (by
      have := (mem_anc.mp hqu).length_le; have := hu.length_le; rw [h] at *; omega))
    exact ⟨(heq q hqw hqne).mp hq1, hqu⟩
  · rintro ⟨hq2, hqu⟩
    have hqw : q <+: w := (mem_anc.mp hqu).trans hu
    have hqne : q ≠ w := fun h => hne (List.IsPrefix.eq_of_length hu (by
      have := (mem_anc.mp hqu).length_le; have := hu.length_le; rw [h] at *; omega))
    exact ⟨(heq q hqw hqne).mpr hq2, hqu⟩

lemma cutAt_sub_congr {n : ℕ} :
    ∀ (v a : Pos n) (T₁ T₂ : PTree n),
      T₁.sub v = T₂.sub v → (cutAt T₁ a).sub v = (cutAt T₂ a).sub v
  | [], [], .leaf, .leaf, _ => rfl
  | [], [], .node _, .node _, _ => rfl
  | [], [], .leaf, .node _, h => by simp [PTree.sub] at h
  | [], [], .node _, .leaf, h => by simp [PTree.sub] at h
  | [], _ :: _, T₁, T₂, h => by simp only [PTree.sub] at h; cases h; rfl
  | _ :: _, [], .leaf, .leaf, _ => rfl
  | _ :: _, [], .leaf, .node _, _ => by simp [cutAt, PTree.sub]
  | _ :: _, [], .node _, .leaf, _ => by simp [cutAt, PTree.sub]
  | _ :: _, [], .node _, .node _, _ => by simp [cutAt, PTree.sub]
  | j :: v', i :: a', .leaf, .leaf, _ => rfl
  | j :: v', i :: a', .leaf, .node c₂, h => by
      cases v' with
      | nil => simp [PTree.sub] at h
      | cons k v'' =>
        simp only [cutAt, PTree.sub] at h ⊢
        split_ifs
        · rw [← cutAt_sub_congr (k :: v'') a' .leaf (c₂ j) h]; cases a' <;> rfl
        · exact h
  | j :: v', i :: a', .node c₁, .leaf, h => by
      cases v' with
      | nil => simp [PTree.sub] at h
      | cons k v'' =>
        simp only [cutAt, PTree.sub] at h ⊢
        split_ifs
        · rw [cutAt_sub_congr (k :: v'') a' (c₁ j) .leaf h]; cases a' <;> rfl
        · exact h
  | j :: v', i :: a', .node c₁, .node c₂, h => by
      simp only [cutAt, PTree.sub] at h ⊢
      split_ifs
      · exact cutAt_sub_congr v' a' (c₁ j) (c₂ j) h
      · exact h

lemma tf_congr_of_sub_eq {n : ℕ} {T₁ T₂ : PTree n} (σ : Pos n → Bool) (ov : Option (Pos n × ℝ))
    {v : Pos n} (hsub : T₁.sub v = T₂.sub v) :
    tf T₁ σ ov v = tf T₂ σ ov v := by
  cases ov with
  | none =>
    simp only [tf, tv, Bridge.occ]
    rw [hsub]
  | some ap =>
    simp only [tf, tvO, Bridge.occ]
    rw [cutAt_sub_congr v ap.1 T₁ T₂ hsub]

private lemma promAt_congr_leaves {n : ℕ} :
    ∀ (T : PTree n) (st₁ st₂ : Pos n → Bool),
      (∀ γ ∈ SC.Proj.leaves T, st₁ γ = st₂ γ) → promAt T st₁ = promAt T st₂
  | .leaf, _, _, _ => rfl
  | .node c, st₁, st₂, hst => by
      have hcond : (∃ i, isLeaf (c i) = true ∧ st₁ [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ st₂ [i] = true) := by
        refine exists_congr fun i => and_congr_right fun hi => ?_
        have hmem : [i] ∈ SC.Proj.leaves (.node c) := by
          rw [mem_leaves_iff_sub_leaf]; simp only [PTree.sub]
          cases hc : c i with
          | leaf => rfl
          | node _ => simp [hc, isLeaf] at hi
        rw [hst [i] hmem]
      unfold promAt
      by_cases h1 : ∃ i, isLeaf (c i) = true ∧ st₁ [i] = true
      · rw [if_pos h1, if_pos (hcond.mp h1)]
      · rw [if_neg h1, if_neg (mt hcond.mpr h1)]
        congr 1; funext i
        exact promAt_congr_leaves (c i) (fun δ => st₁ (i :: δ)) (fun δ => st₂ (i :: δ))
          (fun γ hγ => hst (i :: γ) (by
            rw [mem_leaves_iff_sub_leaf] at hγ ⊢; simpa [PTree.sub] using hγ))

/-- `D8.marks` inside `promAt (D8.T0D D)` and `actT K.bblk (D8.T0D D) sp` is independent of `pins`! -/
def marksClean {d : ℕ} (x : Instc d) (D : D8.SlotD x.V d) (pm : D8.Dart x → Bool) :
    D8.Stops d :=
  fun γ => decide ((CompT11.layLab D.c γ).isSome) && pm (D8.occEdgeD D γ)

lemma promAt_marks_eq_clean {d : ℕ} (x : Instc d) (K : PhiConst2) (D : D8.SlotD x.V d)
    (s : D8.Deform d) (pm : D8.Dart x → Bool) :
    promAt (D8.T0D D) (D8.marks x D (D8.terminals x K D s ∪ D8.terminals x K D none) pm) =
      promAt (D8.T0D D) (marksClean x D pm) := by
  refine promAt_congr_leaves (D8.T0D D) _ _ fun γ hγ => ?_
  unfold D8.marks marksClean D8.terminals D8.layout
  by_cases hlab : (CompT11.layLab D.c γ).isSome
  · have hmem : γ ∈ (SC.Proj.leaves (D8.T0D D)).filter fun γ => (CompT11.layLab D.c γ).isSome :=
      mem_filter.mpr ⟨hγ, hlab⟩
    simp [hlab, hmem]
  · have hnot2 : γ ∉ (SC.Proj.leaves (D8.T0D D)).filter fun γ => (CompT11.layLab D.c γ).isSome :=
      fun h => hlab (mem_filter.mp h).2
    simp [hlab, hnot2]

lemma actT_marks_eq_clean {d : ℕ} (x : Instc d) (K : PhiConst2) (D : D8.SlotD x.V d)
    (sp : D8.Stops d) (v : ℂ) (pm : D8.Dart x → Bool) :
    actT K.bblk (D8.T0D D) sp
      (D8.marks x D (D8.terminals x K D (some (sp, v)) ∪ D8.terminals x K D none) pm) =
      actT K.bblk (D8.T0D D) sp (marksClean x D pm) := by
  unfold actT
  refine promAt_congr_leaves (shortAt K.bblk (D8.T0D D) sp) _ _ fun γ hγ => ?_
  unfold D8.marks marksClean D8.terminals D8.layout
  by_cases hlab : (CompT11.layLab D.c γ).isSome
  · have hmem : γ ∈ (SC.Proj.leaves (shortAt K.bblk (D8.T0D D) sp)).filter
        fun γ => (CompT11.layLab D.c γ).isSome := mem_filter.mpr ⟨hγ, hlab⟩
    simp [hlab, hmem]
  · have hnot1 : γ ∉ (SC.Proj.leaves (shortAt K.bblk (D8.T0D D) sp)).filter
        fun γ => (CompT11.layLab D.c γ).isSome := fun h => hlab (mem_filter.mp h).2
    have hnot2 : γ ∉ (SC.Proj.leaves (D8.T0D D)).filter fun γ => (CompT11.layLab D.c γ).isSome :=
      fun h => hlab (mem_filter.mp h).2
    simp [hlab, hnot1, hnot2]

lemma k4case2_maskSp_congr {n : ℕ} {L b Bbuf : ℕ} (ω : ℝ) (g : ℕ) (T0 : PTree n)
    (J : ℕ → Fin (n + 1)) {B₁ B₂ : Finset (Pos n)}
    (hB₁ : B₁ ⊆ SCShort.regRootsT0 L b T0) (hB₂ : B₂ ⊆ SCShort.regRootsT0 L b T0)
    (heq : B₁ ∩ anc (k4a L Bbuf ω g J) = B₂ ∩ anc (k4a L Bbuf ω g J)) :
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => maskSp L b T0 B₁ p = true) =
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => maskSp L b T0 B₂ p = true) := by
  unfold SC.Phi.K4.k4case2
  dsimp only
  have hsp_chain : ∀ k ≤ la L (lamK ω g Bbuf) / L,
      maskSp L b T0 B₁ (SC.Phi.K4.chainPath J (k * L)) =
        maskSp L b T0 B₂ (SC.Phi.K4.chainPath J (k * L)) := by
    intro k hk
    have hpre : SC.Phi.K4.chainPath J (k * L) <+: k4a L Bbuf ω g J := by
      unfold SC.Phi.K4.chainPath k4a
      have hle : k * L ≤ la L (lamK ω g Bbuf) := Nat.mul_le_of_le_div L k _ hk
      have hlist : List.range (k * L) <+: List.range (la L (lamK ω g Bbuf)) := by
        refine ⟨(List.range (la L (lamK ω g Bbuf) - k * L)).map (k * L + ·), ?_⟩
        rw [← List.range_add, Nat.add_sub_of_le hle]
      exact hlist.map J
    have hsub := anc_subset_of_prefix hpre
    apply maskSp_congr hB₁ hB₂
    ext q; simp only [mem_inter]
    constructor
    · rintro ⟨hq1, hqk⟩
      have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqk, and_true] at this
      exact ⟨this.mp hq1, hqk⟩
    · rintro ⟨hq2, hqk⟩
      have := Finset.ext_iff.mp heq q; simp only [mem_inter, hsub hqk, and_true] at this
      exact ⟨this.mpr hq2, hqk⟩
  have hiff : (∃ k ≤ la L (lamK ω g Bbuf) / L, maskSp L b T0 B₁ (SC.Phi.K4.chainPath J (k * L)) = true) ↔
      (∃ k ≤ la L (lamK ω g Bbuf) / L, maskSp L b T0 B₂ (SC.Phi.K4.chainPath J (k * L)) = true) :=
    exists_congr fun k => and_congr_right fun hk => by rw [hsp_chain k hk]
  by_cases h1 : ∃ k ≤ la L (lamK ω g Bbuf) / L,
      maskSp L b T0 B₁ (SC.Phi.K4.chainPath J (k * L)) = true
  · have h2 := hiff.mp h1; simp [h1, h2]
  · have h2 := mt hiff.mpr h1; simp [h1, h2]

end MaskLocality

/-! ## 3. `TaylorRep` algebra -/

section TaylorRepAlgebra

lemma taylorCoef_zero_val (f : ℂ → ℂ) : taylorCoef 0 f = f 0 := by
  simp [taylorCoef]

lemma taylorCoef_const_zero (c : ℂ) : taylorCoef 0 (fun _ => c) = c := by
  simp [taylorCoef]

lemma taylorCoef_const_succ (c : ℂ) (b : ℕ) : taylorCoef (b + 1) (fun _ => c) = 0 := by
  simp [taylorCoef, iteratedDeriv_const]

lemma taylorCoef_add {f g : ℂ → ℂ} (b : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorCoef b (fun v => f v + g v) = taylorCoef b f + taylorCoef b g := by
  unfold taylorCoef
  rw [iteratedDeriv_fun_add (n := b) hf.contDiffAt hg.contDiffAt, mul_add]

lemma taylorCoef_neg (b : ℕ) (f : ℂ → ℂ) :
    taylorCoef b (fun v => -f v) = -taylorCoef b f := by
  unfold taylorCoef; rw [iteratedDeriv_fun_neg, mul_neg]

lemma taylorCoef_sub {f g : ℂ → ℂ} (b : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorCoef b (fun v => f v - g v) = taylorCoef b f - taylorCoef b g := by
  have h1 : taylorCoef b (fun v => f v + (-g) v) = taylorCoef b f + taylorCoef b (-g) :=
    taylorCoef_add b hf hg.neg
  have h2 : taylorCoef b (-g) = -taylorCoef b g := taylorCoef_neg b g
  have heq : (fun v => f v - g v) = fun v => f v + (-g) v := by funext v; simp [sub_eq_add_neg]
  rw [heq, h1, h2]; ring

lemma taylorCoef_const_mul (b : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    taylorCoef b (fun v => c * f v) = c * taylorCoef b f := by
  unfold taylorCoef; rw [iteratedDeriv_const_mul_field, mul_left_comm]

lemma taylorCoef_mul {f g : ℂ → ℂ} (b : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorCoef b (fun v => f v * g v) =
      ∑ i ∈ range (b + 1), taylorCoef i f * taylorCoef (b - i) g := by
  unfold taylorCoef
  rw [iteratedDeriv_fun_mul (n := b) hf.contDiffAt hg.contDiffAt, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hle := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hfac : (b.choose i : ℂ) * i.factorial * (b - i).factorial = (b.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hne (j : ℕ) : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have he : (b.factorial : ℂ)⁻¹ * b.choose i =
      (i.factorial : ℂ)⁻¹ * ((b - i).factorial : ℂ)⁻¹ := by
    field_simp [hne]
    linear_combination hfac
  rw [← mul_assoc, ← mul_assoc, he]
  ring

lemma taylorCoef_id_mul_zero (f : ℂ → ℂ) : taylorCoef 0 (fun w => w * f w) = 0 := by
  simp [taylorCoef]

lemma taylorCoef_id_mul_succ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (b : ℕ) :
    taylorCoef (b + 1) (fun w => w * f w) = taylorCoef b f := by
  have hmul : taylorCoef (b + 1) (fun w => id w * f w) =
      ∑ i ∈ range (b + 1 + 1), taylorCoef i id * taylorCoef (b + 1 - i) f :=
    taylorCoef_mul (b + 1) analyticAt_id hf
  change taylorCoef (b + 1) (fun w => id w * f w) = taylorCoef b f
  rw [hmul]
  have hid : ∀ i, taylorCoef i (id : ℂ → ℂ) = if i = 1 then 1 else 0 := fun i => by
    cases i with
    | zero => simp [taylorCoef]
    | succ i =>
      cases i with
      | zero => simp [taylorCoef, iteratedDeriv_one]
      | succ i =>
        unfold taylorCoef
        have hd : deriv (id : ℂ → ℂ) = fun _ => (1 : ℂ) := by
          funext w; exact deriv_id w
        rw [iteratedDeriv_succ', hd, iteratedDeriv_const]
        simp
  rw [Finset.sum_eq_single 1]
  · simp [hid 1]
  · intro i _ hi; simp [hid i, hi]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma analyticAt_of_differentiableOn_ball {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r)) : AnalyticAt ℂ G 0 := by
  have hsub : Metric.closedBall (0 : ℂ) (⟨r / 2, by positivity⟩ : NNReal) ⊆ Metric.ball (0 : ℂ) r := by
    intro w hw; rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]; change ‖w‖ ≤ r / 2 at hw; linarith
  exact ((hdiff.mono hsub).hasFPowerSeriesOnBall (show (0 : NNReal) < ⟨r / 2, by positivity⟩ by
    change (0 : ℝ) < r / 2; positivity)).analyticAt

/-- Taylor coefficient representation of `F : Mask → ℂ → ℂ` with fixed base `S` and slope `M`
for `extraPrefixes S (Δ i)`. -/
def TaylorRep {n : ℕ} (U S : Finset (Pos n)) (M : ℕ) (F : Finset (Pos n) → ℂ → ℂ) : Prop :=
  ∀ b : ℕ, ∃ (k : ℕ) (Δ : Fin k → Finset (Pos n)) (f : Fin k → Finset (Pos n) → ℂ),
    (∀ i, (extraPrefixes S (Δ i)).card ≤ b * M) ∧
    ∀ B ∈ U.powerset, taylorCoef b (F B) = ∑ i, f i (B ∩ (S ∪ Δ i))

lemma TaylorRep.const {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} (c : Finset (Pos n) → ℂ)
    (hc : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S → c B₁ = c B₂) :
    TaylorRep U S M (fun B _ => c B) := by
  intro b
  cases b with
  | zero =>
    refine ⟨1, fun _ => ∅, fun _ X => c X, fun _ => by simp [extraPrefixes_empty], fun B hB => ?_⟩
    simp only [taylorCoef_const_zero, Fin.sum_univ_one, union_empty]
    have hBS : B ∩ S ∈ U.powerset := mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hB))
    exact hc B hB (B ∩ S) hBS (by ext u; simp)
  | succ b =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun B _ => ?_⟩
    simp [taylorCoef_const_succ]

lemma TaylorRep.const_indep {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} (c : ℂ) :
    TaylorRep U S M (fun _ _ => c) :=
  TaylorRep.const (fun _ => c) (fun _ _ _ _ _ => rfl)

lemma TaylorRep.mono {n : ℕ} {U S₁ S₂ : Finset (Pos n)} {M₁ M₂ : ℕ} {F : Finset (Pos n) → ℂ → ℂ}
    (hS : S₁ ⊆ S₂) (hM : M₁ ≤ M₂) (hF : TaylorRep U S₁ M₁ F) :
    TaylorRep U S₂ M₂ F := by
  intro b
  obtain ⟨k, Δ, f, hΔ, hf⟩ := hF b
  refine ⟨k, Δ, fun i X => f i (X ∩ (S₁ ∪ Δ i)), fun i => ?_, fun B hB => ?_⟩
  · exact ((card_le_card (extraPrefixes_mono_left hS (Δ i))).trans (hΔ i)).trans
      (Nat.mul_le_mul_left b hM)
  · rw [hf B hB]
    refine sum_congr rfl fun i _ => congrArg (f i) ?_
    ext u; simp only [mem_inter, mem_union]
    tauto

lemma TaylorRep.add {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} {F G : Finset (Pos n) → ℂ → ℂ}
    (hFan : ∀ B ∈ U.powerset, AnalyticAt ℂ (F B) 0)
    (hGan : ∀ B ∈ U.powerset, AnalyticAt ℂ (G B) 0)
    (hF : TaylorRep U S M F) (hG : TaylorRep U S M G) :
    TaylorRep U S M (fun B w => F B w + G B w) := by
  intro b
  obtain ⟨k₁, Δ₁, f₁, hΔ₁, hf₁⟩ := hF b
  obtain ⟨k₂, Δ₂, f₂, hΔ₂, hf₂⟩ := hG b
  let e := finSumFinEquiv (m := k₁) (n := k₂)
  refine ⟨k₁ + k₂, fun i => Sum.elim Δ₁ Δ₂ (e.symm i), fun i => Sum.elim f₁ f₂ (e.symm i),
    fun i => ?_, fun B hB => ?_⟩
  · dsimp only
    cases e.symm i with
    | inl j => exact hΔ₁ j
    | inr j => exact hΔ₂ j
  · dsimp only
    rw [taylorCoef_add b (hFan B hB) (hGan B hB), hf₁ B hB, hf₂ B hB]
    symm
    rw [Fintype.sum_equiv e.symm _ (fun x => Sum.elim f₁ f₂ x (B ∩ (S ∪ Sum.elim Δ₁ Δ₂ x)))
      (fun _ => rfl), Fintype.sum_sum_type]
    rfl

lemma TaylorRep.neg {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} {F : Finset (Pos n) → ℂ → ℂ}
    (hF : TaylorRep U S M F) :
    TaylorRep U S M (fun B w => -F B w) := by
  intro b
  obtain ⟨k, Δ, f, hΔ, hf⟩ := hF b
  refine ⟨k, Δ, fun i X => -f i X, hΔ, fun B hB => ?_⟩
  rw [taylorCoef_neg, hf B hB, Finset.sum_neg_distrib]

lemma TaylorRep.sub {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} {F G : Finset (Pos n) → ℂ → ℂ}
    (hFan : ∀ B ∈ U.powerset, AnalyticAt ℂ (F B) 0)
    (hGan : ∀ B ∈ U.powerset, AnalyticAt ℂ (G B) 0)
    (hF : TaylorRep U S M F) (hG : TaylorRep U S M G) :
    TaylorRep U S M (fun B w => F B w - G B w) := by
  have heq : (fun B w => F B w - G B w) = fun B w => F B w + (-G B w) := by
    funext B w; ring
  rw [heq]
  exact hF.add hFan (fun B hB => (hGan B hB).neg) hG.neg

lemma TaylorRep.const_mul {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} (c : ℂ)
    {F : Finset (Pos n) → ℂ → ℂ} (hF : TaylorRep U S M F) :
    TaylorRep U S M (fun B w => c * F B w) := by
  intro b
  obtain ⟨k, Δ, f, hΔ, hf⟩ := hF b
  refine ⟨k, Δ, fun i X => c * f i X, hΔ, fun B hB => ?_⟩
  rw [taylorCoef_const_mul, hf B hB, mul_sum]

lemma TaylorRep.finset_sum {n : ℕ} {α : Type*} [DecidableEq α] {U S : Finset (Pos n)} {M : ℕ}
    (s : Finset α) (F : α → Finset (Pos n) → ℂ → ℂ)
    (hFan : ∀ a ∈ s, ∀ B ∈ U.powerset, AnalyticAt ℂ (F a B) 0)
    (hF : ∀ a ∈ s, TaylorRep U S M (F a)) :
    TaylorRep U S M (fun B w => ∑ a ∈ s, F a B w) := by
  induction s using Finset.induction_on with
  | empty => simpa using TaylorRep.const_indep 0
  | insert a s ha ih =>
    have heq : (fun B w => ∑ x ∈ insert a s, F x B w) =
        fun B w => F a B w + ∑ x ∈ s, F x B w := by
      funext B w; exact sum_insert ha
    rw [heq]
    have hsum_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => ∑ x ∈ s, F x B w) 0 := fun B hB =>
      Finset.analyticAt_fun_sum s fun x hx => hFan x (mem_insert_of_mem hx) B hB
    exact (hF a (mem_insert_self a s)).add (hFan a (mem_insert_self a s)) hsum_an
      (ih (fun x hx => hFan x (mem_insert_of_mem hx)) (fun x hx => hF x (mem_insert_of_mem hx)))

private lemma TaylorRep.combine_pair {n : ℕ} {S : Finset (Pos n)} {M b₁ b₂ : ℕ}
    {k₁ k₂ : ℕ} {Δ₁ : Fin k₁ → Finset (Pos n)} {Δ₂ : Fin k₂ → Finset (Pos n)}
    {f₁ : Fin k₁ → Finset (Pos n) → ℂ} {f₂ : Fin k₂ → Finset (Pos n) → ℂ}
    (hΔ₁ : ∀ i, (extraPrefixes S (Δ₁ i)).card ≤ b₁ * M)
    (hΔ₂ : ∀ j, (extraPrefixes S (Δ₂ j)).card ≤ b₂ * M) :
    ∃ (k : ℕ) (Δ : Fin k → Finset (Pos n)) (f : Fin k → Finset (Pos n) → ℂ),
      (∀ t, (extraPrefixes S (Δ t)).card ≤ (b₁ + b₂) * M) ∧
      ∀ B : Finset (Pos n),
        (∑ i, f₁ i (B ∩ (S ∪ Δ₁ i))) * (∑ j, f₂ j (B ∩ (S ∪ Δ₂ j))) =
          ∑ t, f t (B ∩ (S ∪ Δ t)) := by
  let e := finProdFinEquiv (m := k₁) (n := k₂)
  refine ⟨k₁ * k₂, fun t => Δ₁ (e.symm t).1 ∪ Δ₂ (e.symm t).2,
    fun t X => f₁ (e.symm t).1 (X ∩ (S ∪ Δ₁ (e.symm t).1)) *
      f₂ (e.symm t).2 (X ∩ (S ∪ Δ₂ (e.symm t).2)),
    fun t => ?_, fun B => ?_⟩
  · calc (extraPrefixes S (Δ₁ (e.symm t).1 ∪ Δ₂ (e.symm t).2)).card
        ≤ (extraPrefixes S (Δ₁ (e.symm t).1)).card + (extraPrefixes S (Δ₂ (e.symm t).2)).card :=
          card_extraPrefixes_union_le S _ _
      _ ≤ b₁ * M + b₂ * M := Nat.add_le_add (hΔ₁ _) (hΔ₂ _)
      _ = (b₁ + b₂) * M := (Nat.add_mul b₁ b₂ M).symm
  · dsimp only
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e.symm _ (fun p : Fin k₁ × Fin k₂ =>
      f₁ p.1 (B ∩ (S ∪ Δ₁ p.1)) * f₂ p.2 (B ∩ (S ∪ Δ₂ p.2))) fun t => ?_
    have h1 : (B ∩ (S ∪ (Δ₁ (e.symm t).1 ∪ Δ₂ (e.symm t).2))) ∩ (S ∪ Δ₁ (e.symm t).1) =
        B ∩ (S ∪ Δ₁ (e.symm t).1) := by ext u; simp only [mem_inter, mem_union]; tauto
    have h2 : (B ∩ (S ∪ (Δ₁ (e.symm t).1 ∪ Δ₂ (e.symm t).2))) ∩ (S ∪ Δ₂ (e.symm t).2) =
        B ∩ (S ∪ Δ₂ (e.symm t).2) := by ext u; simp only [mem_inter, mem_union]; tauto
    rw [h1, h2]

private lemma finset_sum_eq_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x) = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma list_map_attach_val {α β : Type*} (l : List α) (g : α → β) :
    (l.attach.map fun x => g x.1) = l.map g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]

private lemma TaylorRep.combine_list {n : ℕ} {S : Finset (Pos n)} {K : ℕ} :
    ∀ (l : List ((k : ℕ) × (Fin k → Finset (Pos n)) × (Fin k → Finset (Pos n) → ℂ))),
      (∀ p ∈ l, ∀ i, (extraPrefixes S (p.2.1 i)).card ≤ K) →
      ∃ (k : ℕ) (Δ : Fin k → Finset (Pos n)) (f : Fin k → Finset (Pos n) → ℂ),
        (∀ i, (extraPrefixes S (Δ i)).card ≤ K) ∧
        ∀ B : Finset (Pos n),
          (l.map fun p => ∑ i, p.2.2 i (B ∩ (S ∪ p.2.1 i))).sum = ∑ i, f i (B ∩ (S ∪ Δ i))
  | [], _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ => by simp⟩
  | p :: l, hl => by
      obtain ⟨k₂, Δ₂, f₂, hΔ₂, hf₂⟩ := TaylorRep.combine_list l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      let e := finSumFinEquiv (m := p.1) (n := k₂)
      refine ⟨p.1 + k₂, fun i => Sum.elim p.2.1 Δ₂ (e.symm i),
        fun i => Sum.elim p.2.2 f₂ (e.symm i), fun i => ?_, fun B => ?_⟩
      · dsimp only
        cases e.symm i with
        | inl j => exact hl p List.mem_cons_self j
        | inr j => exact hΔ₂ j
      · dsimp only
        rw [List.map_cons, List.sum_cons, hf₂ B]
        symm
        rw [Fintype.sum_equiv e.symm _ (fun x => Sum.elim p.2.2 f₂ x (B ∩ (S ∪ Sum.elim p.2.1 Δ₂ x)))
          (fun _ => rfl), Fintype.sum_sum_type]
        rfl

lemma TaylorRep.mul {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} {F G : Finset (Pos n) → ℂ → ℂ}
    (hFan : ∀ B ∈ U.powerset, AnalyticAt ℂ (F B) 0)
    (hGan : ∀ B ∈ U.powerset, AnalyticAt ℂ (G B) 0)
    (hF : TaylorRep U S M F) (hG : TaylorRep U S M G) :
    TaylorRep U S M (fun B w => F B w * G B w) := by
  intro b
  have hterm : ∀ j ∈ range (b + 1),
      ∃ (k : ℕ) (Δ : Fin k → Finset (Pos n)) (f : Fin k → Finset (Pos n) → ℂ),
        (∀ i, (extraPrefixes S (Δ i)).card ≤ b * M) ∧
        ∀ B ∈ U.powerset, taylorCoef j (F B) * taylorCoef (b - j) (G B) =
          ∑ i, f i (B ∩ (S ∪ Δ i)) := by
    intro j hj
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
    obtain ⟨k₁, Δ₁, f₁, hΔ₁, hf₁⟩ := hF j
    obtain ⟨k₂, Δ₂, f₂, hΔ₂, hf₂⟩ := hG (b - j)
    obtain ⟨k, Δ, f, hΔ, hprod⟩ := TaylorRep.combine_pair hΔ₁ hΔ₂
    refine ⟨k, Δ, f, fun i => ?_, fun B hB => ?_⟩
    · have h1 := hΔ i; rwa [Nat.add_sub_of_le hjb] at h1
    · rw [hf₁ B hB, hf₂ B hB, hprod B]
  choose k Δ f hΔ hf using hterm
  let l : List ((m : ℕ) × (Fin m → Finset (Pos n)) × (Fin m → Finset (Pos n) → ℂ)) :=
    (List.range (b + 1)).attach.map fun ⟨j, hj⟩ =>
      let hj' : j ∈ range (b + 1) := mem_range.mpr (List.mem_range.mp hj)
      ⟨k j hj', Δ j hj', f j hj'⟩
  obtain ⟨kt, Δt, ft, hΔt, hft⟩ := TaylorRep.combine_list l (by
    intro p hp
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := List.mem_map.mp hp
    exact hΔ j (mem_range.mpr (List.mem_range.mp hj)))
  refine ⟨kt, Δt, ft, hΔt, fun B hB => ?_⟩
  rw [taylorCoef_mul b (hFan B hB) (hGan B hB), ← hft B, finset_sum_eq_toList_map_sum]
  simp only [l, List.map_map, Function.comp_def]
  have hrl : (range (b + 1)).toList.Perm (List.range (b + 1)) := by
    refine List.perm_ext_iff_of_nodup (Finset.nodup_toList _) List.nodup_range |>.mpr ?_
    intro x; simp
  rw [hrl.map _ |>.sum_eq]
  trans ((List.range (b + 1)).attach.map fun x =>
      taylorCoef x.1 (F B) * taylorCoef (b - x.1) (G B)).sum
  · exact congrArg List.sum (list_map_attach_val (List.range (b + 1))
      (fun j => taylorCoef j (F B) * taylorCoef (b - j) (G B))).symm
  · congr 1
    exact List.map_congr_left fun ⟨j, hj⟩ _ => hf j (mem_range.mpr (List.mem_range.mp hj)) B hB

lemma TaylorRep.finset_prod {n : ℕ} {α : Type*} [DecidableEq α] {U S : Finset (Pos n)} {M : ℕ}
    (s : Finset α) (F : α → Finset (Pos n) → ℂ → ℂ)
    (hFan : ∀ a ∈ s, ∀ B ∈ U.powerset, AnalyticAt ℂ (F a B) 0)
    (hF : ∀ a ∈ s, TaylorRep U S M (F a)) :
    TaylorRep U S M (fun B w => ∏ a ∈ s, F a B w) := by
  induction s using Finset.induction_on with
  | empty => simpa using TaylorRep.const_indep 1
  | insert a s ha ih =>
    have heq : (fun B w => ∏ x ∈ insert a s, F x B w) =
        fun B w => F a B w * ∏ x ∈ s, F x B w := by
      funext B w; exact prod_insert ha
    rw [heq]
    have hprod_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => ∏ x ∈ s, F x B w) 0 := fun B hB =>
      Finset.analyticAt_fun_prod s fun x hx => hFan x (mem_insert_of_mem hx) B hB
    exact (hF a (mem_insert_self a s)).mul (hFan a (mem_insert_self a s)) hprod_an
      (ih (fun x hx => hFan x (mem_insert_of_mem hx)) (fun x hx => hF x (mem_insert_of_mem hx)))

/-- Reciprocal closure of `TaylorRep` via the Cauchy product `G * G⁻¹ = 1`. -/
lemma TaylorRep.inv {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} {G : Finset (Pos n) → ℂ → ℂ}
    (hS : activePrefixes S ⊆ S)
    (hGan : ∀ B ∈ U.powerset, AnalyticAt ℂ (G B) 0)
    (hGne : ∀ B ∈ U.powerset, G B 0 ≠ 0)
    (hG : TaylorRep U S M G) :
    TaylorRep U S M (fun B w => (G B w)⁻¹) := by
  -- First, `G B 0` depends only on `B ∩ S`.
  have hG0_dep : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S → G B₁ 0 = G B₂ 0 := by
    obtain ⟨k0, Δ0, f0, hΔ0, hf0⟩ := hG 0
    intro B₁ hB₁ B₂ hB₂ heq
    rw [← taylorCoef_zero_val (G B₁), hf0 B₁ hB₁, ← taylorCoef_zero_val (G B₂), hf0 B₂ hB₂]
    refine sum_congr rfl fun i _ => congrArg (f0 i) ?_
    have hsub : Δ0 i ⊆ S := subset_of_extraPrefixes_card_zero hS (Nat.eq_zero_of_le_zero (by simpa using hΔ0 i))
    rw [union_eq_left.mpr hsub, heq]
  have hinv_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => (G B w)⁻¹) 0 :=
    fun B hB => (hGan B hB).inv (hGne B hB)
  -- Strong induction on `b`.
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero =>
      refine ⟨1, fun _ => ∅, fun _ X => (G X 0)⁻¹, fun _ => by simp [extraPrefixes_empty],
        fun B hB => ?_⟩
      simp only [taylorCoef_zero_val, Fin.sum_univ_one, union_empty]
      have hBS : B ∩ S ∈ U.powerset := mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hB))
      rw [hG0_dep B hB (B ∩ S) hBS (by ext u; simp)]
    | succ b' =>
      -- `taylorCoef (b' + 1) (G B)⁻¹ = -(G B 0)⁻¹ * ∑_{j=1}^{b'+1} taylorCoef j (G B) * taylorCoef (b'+1-j) (G B)⁻¹`
      have hrec : ∀ B ∈ U.powerset, taylorCoef (b' + 1) (fun w => (G B w)⁻¹) =
          ∑ j ∈ Icc 1 (b' + 1),
            (-(G B 0)⁻¹) * (taylorCoef j (G B) * taylorCoef (b' + 1 - j) (fun w => (G B w)⁻¹)) := by
        intro B hB
        have hev : (fun w => G B w * (G B w)⁻¹) =ᶠ[nhds 0] fun _ => (1 : ℂ) := by
          filter_upwards [(hGan B hB).continuousAt.eventually_ne (hGne B hB)] with w hw
          exact mul_inv_cancel₀ hw
        have htc : taylorCoef (b' + 1) (fun w => G B w * (G B w)⁻¹) = 0 := by
          unfold taylorCoef
          rw [Filter.EventuallyEq.iteratedDeriv_eq (b' + 1) hev, iteratedDeriv_const]
          simp
        rw [taylorCoef_mul (b' + 1) (hGan B hB) (hinv_an B hB)] at htc
        rw [Finset.sum_range_succ'] at htc
        simp only [Nat.sub_zero, taylorCoef_zero_val] at htc
        have hsum_eq : ∑ x ∈ range (b' + 1),
            taylorCoef (x + 1) (G B) * taylorCoef (b' + 1 - (x + 1)) (fun w => (G B w)⁻¹) =
            ∑ j ∈ Icc 1 (b' + 1),
            taylorCoef j (G B) * taylorCoef (b' + 1 - j) (fun w => (G B w)⁻¹) := by
          refine Finset.sum_bij (fun x _ => x + 1) (fun x hx => by
            rw [mem_Icc]; have := mem_range.mp hx; omega) (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j - 1, mem_range.mpr (by rw [mem_Icc] at hj; omega),
              by rw [mem_Icc] at hj; omega⟩) (fun _ _ => rfl)
        rw [hsum_eq] at htc
        have hne := hGne B hB
        rw [← mul_sum]
        have hsolve : G B 0 * taylorCoef (b' + 1) (fun w => (G B w)⁻¹) =
            -(∑ j ∈ Icc 1 (b' + 1),
              taylorCoef j (G B) * taylorCoef (b' + 1 - j) (fun w => (G B w)⁻¹)) :=
          eq_neg_of_add_eq_zero_right htc
        calc taylorCoef (b' + 1) (fun w => (G B w)⁻¹)
            = (G B 0)⁻¹ * (G B 0 * taylorCoef (b' + 1) (fun w => (G B w)⁻¹)) := by
              field_simp [hne]
          _ = -(G B 0)⁻¹ * ∑ j ∈ Icc 1 (b' + 1),
              taylorCoef j (G B) * taylorCoef (b' + 1 - j) (fun w => (G B w)⁻¹) := by
              rw [hsolve]; ring
      have hterm : ∀ j ∈ Icc 1 (b' + 1),
          ∃ (k : ℕ) (Δ : Fin k → Finset (Pos n)) (f : Fin k → Finset (Pos n) → ℂ),
            (∀ i, (extraPrefixes S (Δ i)).card ≤ (b' + 1) * M) ∧
            ∀ B ∈ U.powerset,
              (-(G B 0)⁻¹) * (taylorCoef j (G B) * taylorCoef (b' + 1 - j) (fun w => (G B w)⁻¹)) =
              ∑ i, f i (B ∩ (S ∪ Δ i)) := by
        intro j hj
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        have hjb : j ≤ b' + 1 := (mem_Icc.mp hj).2
        obtain ⟨k₁, Δ₁, f₁, hΔ₁, hf₁⟩ := hG j
        obtain ⟨k₂, Δ₂, f₂, hΔ₂, hf₂⟩ := ih (b' + 1 - j) (by omega)
        obtain ⟨k, Δ, f, hΔ, hprod⟩ := TaylorRep.combine_pair hΔ₁ hΔ₂
        refine ⟨k, Δ, fun i X => -(G (X ∩ S) 0)⁻¹ * f i X, fun i => ?_, fun B hB => ?_⟩
        · have h1 := hΔ i; rwa [Nat.add_sub_of_le hjb] at h1
        · rw [hf₁ B hB, hf₂ B hB, hprod B, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          dsimp only
          have hXS : (B ∩ (S ∪ Δ i)) ∩ S = B ∩ S := by ext u; simp only [mem_inter, mem_union]; tauto
          have hBS : B ∩ S ∈ U.powerset := mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hB))
          rw [hXS, hG0_dep B hB (B ∩ S) hBS (by ext u; simp)]
      choose k Δ f hΔ hf using hterm
      let l : List ((m : ℕ) × (Fin m → Finset (Pos n)) × (Fin m → Finset (Pos n) → ℂ)) :=
        (Icc 1 (b' + 1)).toList.attach.map fun ⟨j, hj⟩ =>
          let hj' : j ∈ Icc 1 (b' + 1) := Finset.mem_toList.mp hj
          ⟨k j hj', Δ j hj', f j hj'⟩
      obtain ⟨kt, Δt, ft, hΔt, hft⟩ := TaylorRep.combine_list l (by
        intro p hp
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := List.mem_map.mp hp
        exact hΔ j (Finset.mem_toList.mp hj))
      refine ⟨kt, Δt, ft, hΔt, fun B hB => ?_⟩
      rw [hrec B hB, ← hft B, finset_sum_eq_toList_map_sum]
      simp only [l, List.map_map, Function.comp_def]
      trans ((Icc 1 (b' + 1)).toList.attach.map fun x =>
          -(G B 0)⁻¹ * (taylorCoef x.1 (G B) * taylorCoef (b' + 1 - x.1) (fun w => (G B w)⁻¹))).sum
      · exact congrArg List.sum (list_map_attach_val (Icc 1 (b' + 1)).toList
          (fun j => -(G B 0)⁻¹ * (taylorCoef j (G B) * taylorCoef (b' + 1 - j) (fun w => (G B w)⁻¹)))).symm
      · congr 1
        exact List.map_congr_left fun ⟨j, hj⟩ _ =>
          hf j (Finset.mem_toList.mp hj) B hB

lemma TaylorRep.div {n : ℕ} {U S : Finset (Pos n)} {M : ℕ} {F G : Finset (Pos n) → ℂ → ℂ}
    (hS : activePrefixes S ⊆ S)
    (hFan : ∀ B ∈ U.powerset, AnalyticAt ℂ (F B) 0)
    (hGan : ∀ B ∈ U.powerset, AnalyticAt ℂ (G B) 0)
    (hGne : ∀ B ∈ U.powerset, G B 0 ≠ 0)
    (hF : TaylorRep U S M F) (hG : TaylorRep U S M G) :
    TaylorRep U S M (fun B w => F B w / G B w) := by
  simp_rw [div_eq_mul_inv]
  exact hF.mul hFan (fun B hB => (hGan B hB).inv (hGne B hB)) (hG.inv hS hGan hGne)

lemma TaylorRep.if_const {n : ℕ} {U S : Finset (Pos n)} {M : ℕ}
    (P : Finset (Pos n) → Prop) [DecidablePred P]
    (hP : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S → (P B₁ ↔ P B₂))
    {F G : Finset (Pos n) → ℂ → ℂ}
    (hF : TaylorRep U S M F) (hG : TaylorRep U S M G) :
    TaylorRep U S M (fun B w => if P B then F B w else G B w) := by
  intro b
  obtain ⟨k₁, Δ₁, f₁, hΔ₁, hf₁⟩ := hF b
  obtain ⟨k₂, Δ₂, f₂, hΔ₂, hf₂⟩ := hG b
  let e := finSumFinEquiv (m := k₁) (n := k₂)
  refine ⟨k₁ + k₂, fun i => Sum.elim Δ₁ Δ₂ (e.symm i),
    fun i X => match e.symm i with
      | .inl j => if P (X ∩ S) then f₁ j X else 0
      | .inr j => if P (X ∩ S) then 0 else f₂ j X,
    fun i => ?_, fun B hB => ?_⟩
  · dsimp only
    cases e.symm i with
    | inl j => exact hΔ₁ j
    | inr j => exact hΔ₂ j
  · dsimp only
    have hBS : B ∩ S ∈ U.powerset := mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hB))
    have hPB : P B ↔ P (B ∩ S) := hP B hB (B ∩ S) hBS (by ext u; simp)
    have hsum_eq : (∑ i : Fin (k₁ + k₂),
        match e.symm i with
        | .inl j => if P (B ∩ (S ∪ Sum.elim Δ₁ Δ₂ (e.symm i)) ∩ S) then f₁ j (B ∩ (S ∪ Sum.elim Δ₁ Δ₂ (e.symm i))) else 0
        | .inr j => if P (B ∩ (S ∪ Sum.elim Δ₁ Δ₂ (e.symm i)) ∩ S) then 0 else f₂ j (B ∩ (S ∪ Sum.elim Δ₁ Δ₂ (e.symm i)))) =
        (∑ j : Fin k₁, if P (B ∩ S) then f₁ j (B ∩ (S ∪ Δ₁ j)) else 0) +
        (∑ j : Fin k₂, if P (B ∩ S) then 0 else f₂ j (B ∩ (S ∪ Δ₂ j))) := by
      rw [Fintype.sum_equiv e.symm _ (fun x => match x with
          | .inl j => if P (B ∩ (S ∪ Δ₁ j) ∩ S) then f₁ j (B ∩ (S ∪ Δ₁ j)) else 0
          | .inr j => if P (B ∩ (S ∪ Δ₂ j) ∩ S) then 0 else f₂ j (B ∩ (S ∪ Δ₂ j)))
        (fun i => by cases h : e.symm i <;> simp), Fintype.sum_sum_type]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        dsimp only
        have hX1 : B ∩ (S ∪ Δ₁ j) ∩ S = B ∩ S := by ext u; simp only [mem_inter, mem_union]; tauto
        rw [hX1]
      · refine sum_congr rfl fun j _ => ?_
        dsimp only
        have hX2 : B ∩ (S ∪ Δ₂ j) ∩ S = B ∩ S := by ext u; simp only [mem_inter, mem_union]; tauto
        rw [hX2]
    rw [hsum_eq]
    by_cases h : P B
    · simp only [if_pos h]
      rw [hf₁ B hB]
      simp [hPB.mp h]
    · simp only [if_neg h]
      rw [hf₂ B hB]
      simp [mt hPB.mpr h]

/-- Key shift lemma: multiplying by `w` absorbs a step `S_step` of extra-prefix size `≤ M`. -/
lemma TaylorRep.shift_mul_w {n : ℕ} {U S S_step : Finset (Pos n)} {M : ℕ}
    {F : Finset (Pos n) → ℂ → ℂ}
    (hstep : (extraPrefixes S S_step).card ≤ M)
    (hFan : ∀ B ∈ U.powerset, AnalyticAt ℂ (F B) 0)
    (hF : TaylorRep U (S ∪ S_step) M F) :
    TaylorRep U S M (fun B w => w * F B w) := by
  intro b
  cases b with
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun B _ => ?_⟩
    simp [taylorCoef_id_mul_zero]
  | succ b' =>
    obtain ⟨k, Δ, f, hΔ, hf⟩ := hF b'
    refine ⟨k, fun i => S_step ∪ Δ i, f, fun i => ?_, fun B hB => ?_⟩
    · calc (extraPrefixes S (S_step ∪ Δ i)).card
          ≤ (extraPrefixes S S_step).card + (extraPrefixes (S ∪ S_step) (Δ i)).card :=
            card_extraPrefixes_step_le S S_step (Δ i)
        _ ≤ M + b' * M := Nat.add_le_add hstep (hΔ i)
        _ = (b' + 1) * M := by ring
    · rw [taylorCoef_id_mul_succ (hFan B hB), hf B hB]
      refine sum_congr rfl fun i _ => by rw [union_assoc]

end TaylorRepAlgebra

end CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Loc
end
