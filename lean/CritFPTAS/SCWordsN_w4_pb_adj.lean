import CritFPTAS.SCWordsCat

/-!
# SC-WORDS node proof: W4-PB-ADJ (`w4_pb_adj`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:277`; source: `proof/words.md:43`.
Reused: `CritFPTAS.SCAn.Poisson.{condExp_apply, mem_cls, mem_indepSets_iff, gExt}`,
`CritFPTAS.SC.Words.Cat.{catSites, catRel, catGraph, catLam, catLam_pos, catFree, CatΩ, catWt,
LipLe, blkSites, blkAgree, catPB}`, `CritFPTAS.{lamc, lamc_pos, indepSets}`.
-/

namespace CritFPTAS.SC.Words

open Real Finset

/-! ### 1. Formal-path graph geometry -/

private lemma catSites_fst_lt {d m : ℕ} {v : ℕ × ℕ} (hv : v ∈ Cat.catSites d m) : v.1 < m := by
  simp only [Cat.catSites, mem_union, mem_product, mem_range] at hv
  rcases hv with ⟨h1, _⟩ | h2
  · exact h1
  · split_ifs at h2 with hm
    · simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl <;> simp <;> omega
    · simp at h2

private lemma catSites_snd_lt {d m : ℕ} {v : ℕ × ℕ} (hv : v ∈ Cat.catSites d m) : v.2 < d + 2 := by
  simp only [Cat.catSites, mem_union, mem_product, mem_range] at hv
  rcases hv with ⟨_, h2⟩ | h2
  · omega
  · split_ifs at h2 with hm
    · simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl <;> simp
    · simp at h2

private lemma catGraph_adj_of_fst_ne {d m : ℕ} {u v : ℕ × ℕ}
    (hadj : (Cat.catGraph d m).Adj u v) (hne : u.1 ≠ v.1) :
    u.2 = 0 ∧ v.2 = 0 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1) := by
  simp only [Cat.catGraph, SimpleGraph.fromRel_adj, Cat.catRel] at hadj
  rcases hadj with ⟨_, h | h⟩
  · rcases h with ⟨hu2, _, h1 | h2 | h3 | h4⟩
    · exact ⟨hu2, h1.1, Or.inl h1.2.1⟩
    · exact absurd h2.1.symm hne
    · rcases h3 with ⟨hu1, rfl⟩
      exact absurd (by simp [hu1]) hne
    · rcases h4 with ⟨_, rfl⟩
      exact absurd rfl hne
  · rcases h with ⟨hv2, _, h1 | h2 | h3 | h4⟩
    · exact ⟨h1.1, hv2, Or.inr h1.2.1⟩
    · exact absurd h2.1 hne
    · rcases h3 with ⟨hv1, rfl⟩
      exact absurd (by simp [hv1]) hne
    · rcases h4 with ⟨_, rfl⟩
      exact absurd rfl hne

private lemma catGraph_adj_leaf {d m : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ Cat.catSites d m) (hleaf : x.2 ≠ 0) (w : ℕ × ℕ) :
    (Cat.catGraph d m).Adj x w ↔ w = (x.1, 0) := by
  simp only [Cat.catGraph, SimpleGraph.fromRel_adj, Cat.catRel]
  constructor
  · rintro ⟨_, h | h⟩
    · exact absurd h.1 hleaf
    · rcases h with ⟨hw2, _, h1 | h2 | h3 | h4⟩
      · exact absurd h1.1 hleaf
      · exact Prod.ext h2.1.symm hw2
      · rcases h3 with ⟨hw1, rfl⟩
        exact Prod.ext hw1 hw2
      · rcases h4 with ⟨_, rfl⟩
        exact Prod.ext rfl hw2
  · rintro rfl
    refine ⟨fun heq => hleaf (congrArg Prod.snd heq), Or.inr ?_⟩
    simp only [Cat.catSites, mem_union, mem_product, mem_range] at hx
    rcases hx with ⟨hx1, hx2⟩ | hx
    · exact ⟨rfl, hx1, Or.inr (Or.inl ⟨rfl, Nat.pos_of_ne_zero hleaf, hx2⟩)⟩
    · split_ifs at hx with hm
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨rfl, hm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨rfl, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
      · simp at hx

private lemma leaf_card_le {d m : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Cat.catSites d m) (i : ℕ) :
    ((S.filter fun v => v.1 = i).erase (i, 0)).card ≤ d + 1 := by
  have hsub : (S.filter fun v => v.1 = i).erase (i, 0) ⊆ ({i} : Finset ℕ) ×ˢ Ico 1 (d + 2) := by
    intro v hv
    rw [mem_erase, mem_filter] at hv
    obtain ⟨hne, hvS, hv1⟩ := hv
    have hv2ne : v.2 ≠ 0 := fun h => hne (Prod.ext hv1 h)
    have hv2lt : v.2 < d + 2 := catSites_snd_lt (hS hvS)
    rw [mem_product, mem_singleton, mem_Ico]
    exact ⟨hv1, by omega, hv2lt⟩
  calc _ ≤ (({i} : Finset ℕ) ×ˢ Ico 1 (d + 2)).card := card_le_card hsub
    _ = d + 1 := by simp

/-! ### 2. Hard-core weighted averages on finite subsets -/

private noncomputable def wtSet (d : ℕ) (A : Finset (ℕ × ℕ)) : ℝ :=
  ∏ v ∈ A, Cat.catLam d v

private noncomputable def wtZ (d m : ℕ) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ A ∈ indepSets (Cat.catGraph d m) S, wtSet d A

private noncomputable def wtSum (d m : ℕ) (S : Finset (ℕ × ℕ)) (g : Finset (ℕ × ℕ) → ℝ) : ℝ :=
  ∑ A ∈ indepSets (Cat.catGraph d m) S, wtSet d A * g A

private noncomputable def wtAvg (d m : ℕ) (S : Finset (ℕ × ℕ)) (g : Finset (ℕ × ℕ) → ℝ) : ℝ :=
  wtSum d m S g / wtZ d m S

private lemma wtSet_pos {d : ℕ} (hd : 2 ≤ d) (A : Finset (ℕ × ℕ)) : 0 < wtSet d A :=
  Finset.prod_pos fun v _ => Cat.catLam_pos hd v

private lemma empty_mem_indepSets {d m : ℕ} (S : Finset (ℕ × ℕ)) :
    (∅ : Finset (ℕ × ℕ)) ∈ indepSets (Cat.catGraph d m) S :=
  (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).2
    ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩

private lemma indepSets_mono {d m : ℕ} {S₁ S₂ : Finset (ℕ × ℕ)} (h : S₁ ⊆ S₂) :
    indepSets (Cat.catGraph d m) S₁ ⊆ indepSets (Cat.catGraph d m) S₂ := by
  intro A hA
  rw [SCAn.Poisson.mem_indepSets_iff] at hA ⊢
  exact ⟨hA.1.trans h, hA.2⟩

private lemma indepSets_sub {d m : ℕ} {S A B : Finset (ℕ × ℕ)}
    (hA : A ∈ indepSets (Cat.catGraph d m) S) (hBA : B ⊆ A) :
    B ∈ indepSets (Cat.catGraph d m) S := by
  rw [SCAn.Poisson.mem_indepSets_iff] at hA ⊢
  exact ⟨hBA.trans hA.1, fun x hx y hy => hA.2 x (hBA hx) y (hBA hy)⟩

private lemma wtZ_pos {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (S : Finset (ℕ × ℕ)) : 0 < wtZ d m S :=
  Finset.sum_pos (fun A _ => wtSet_pos hd A) ⟨∅, empty_mem_indepSets S⟩

private lemma wtZ_mono {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {S₁ S₂ : Finset (ℕ × ℕ)} (h : S₁ ⊆ S₂) :
    wtZ d m S₁ ≤ wtZ d m S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (indepSets_mono h) (fun A _ _ => (wtSet_pos hd A).le)

private lemma wtAvg_sub_le {d m : ℕ} (hd : 2 ≤ d) (S : Finset (ℕ × ℕ))
    (g₁ g₂ : Finset (ℕ × ℕ) → ℝ) {B : ℝ}
    (hB : ∀ A ∈ indepSets (Cat.catGraph d m) S, |g₁ A - g₂ A| ≤ B) :
    |wtAvg d m S g₁ - wtAvg d m S g₂| ≤ B := by
  have hZ : 0 < wtZ d m S := wtZ_pos hd m S
  have heq : wtAvg d m S g₁ - wtAvg d m S g₂ =
      (∑ A ∈ indepSets (Cat.catGraph d m) S, wtSet d A * (g₁ A - g₂ A)) / wtZ d m S := by
    unfold wtAvg wtSum
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [heq, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∑ A ∈ indepSets (Cat.catGraph d m) S, wtSet d A * (g₁ A - g₂ A)|
      ≤ ∑ A ∈ indepSets (Cat.catGraph d m) S, |wtSet d A * (g₁ A - g₂ A)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A ∈ indepSets (Cat.catGraph d m) S, wtSet d A * |g₁ A - g₂ A| :=
        Finset.sum_congr rfl fun A _ => by rw [abs_mul, abs_of_pos (wtSet_pos hd A)]
    _ ≤ ∑ A ∈ indepSets (Cat.catGraph d m) S, wtSet d A * B :=
        Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hB A hA) (wtSet_pos hd A).le
    _ = B * wtZ d m S := by unfold wtZ; rw [← Finset.sum_mul, mul_comm]

private lemma wt_lip_sub {d m : ℕ} {S : Finset (ℕ × ℕ)} {g : Finset (ℕ × ℕ) → ℝ} {K : ℝ}
    (hg : ∀ A ∈ indepSets (Cat.catGraph d m) S, ∀ B ∈ indepSets (Cat.catGraph d m) S,
      (A \ B ∪ B \ A).card ≤ 1 → |g A - g B| ≤ K) :
    ∀ n : ℕ, ∀ A B : Finset (ℕ × ℕ), A ∈ indepSets (Cat.catGraph d m) S →
      B ⊆ A → (A \ B).card = n → |g A - g B| ≤ n * K := by
  intro n
  induction n with
  | zero =>
    intro A B _ hBA hn
    have hAB : A = B := by
      apply le_antisymm _ hBA
      intro x hx
      by_contra hxB
      have hmem : x ∈ A \ B := mem_sdiff.mpr ⟨hx, hxB⟩
      rw [card_eq_zero] at hn
      rw [hn] at hmem
      exact notMem_empty x hmem
    subst hAB
    simp
  | succ n ih =>
    intro A B hA hBA hn
    obtain ⟨x, hx⟩ : (A \ B).Nonempty := card_pos.mp (by omega)
    obtain ⟨hxA, hxB⟩ := mem_sdiff.mp hx
    set A' := A.erase x
    have hA' : A' ∈ indepSets (Cat.catGraph d m) S := indepSets_sub hA (erase_subset x A)
    have hBA' : B ⊆ A' := fun z hz => mem_erase.mpr ⟨fun h => hxB (h ▸ hz), hBA hz⟩
    have hn' : (A' \ B).card = n := by
      rw [erase_sdiff_comm, card_erase_of_mem hx]; omega
    have hflip : (A \ A' ∪ A' \ A).card ≤ 1 := by
      have hsub : A \ A' ∪ A' \ A ⊆ {x} := by
        intro z hz
        rw [mem_union] at hz
        rcases hz with hz | hz
        · obtain ⟨hzA, hzA'⟩ := mem_sdiff.mp hz
          rw [mem_singleton]
          by_contra hzx
          exact hzA' (mem_erase.mpr ⟨hzx, hzA⟩)
        · obtain ⟨hzA', hzA⟩ := mem_sdiff.mp hz
          exact absurd (mem_of_mem_erase hzA') hzA
      exact le_trans (card_le_card hsub) (by simp)
    have h1 := hg A hA A' hA' hflip
    have h2 := ih A' B hA' hBA' hn'
    calc |g A - g B| = |(g A - g A') + (g A' - g B)| := by ring_nf
      _ ≤ |g A - g A'| + |g A' - g B| := abs_add_le _ _
      _ ≤ K + n * K := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * K := by push_cast; ring

/-! ### 3. Caterpillar peeling induction -/

private def IsPathIdx : List ℕ → Prop
  | [] => True
  | i :: t =>
      (∀ x ∈ t, (x = i + 1 ∨ i = x + 1) → t.head? = some x) ∧
      (∀ x ∈ t, x ≠ i) ∧
      IsPathIdx t

private lemma isPathIdx_of_lt : ∀ {ps : List ℕ}, ps.Pairwise (· < ·) → IsPathIdx ps
  | [], _ => trivial
  | [_], _ => ⟨by simp, by simp, trivial⟩
  | i :: j :: t, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := h
    have hij : i < j := h1 j (by simp)
    have h2' := h2
    rw [List.pairwise_cons] at h2'
    refine ⟨?_, fun x hx => (h1 x hx).ne', isPathIdx_of_lt h2⟩
    intro x hx hadj
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · rfl
    · have hjx : j < x := h2'.1 x hxt
      omega

private lemma isPathIdx_of_gt : ∀ {ps : List ℕ}, ps.Pairwise (· > ·) → IsPathIdx ps
  | [], _ => trivial
  | [_], _ => ⟨by simp, by simp, trivial⟩
  | i :: j :: t, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := h
    have hji : j < i := h1 j (by simp)
    have h2' := h2
    rw [List.pairwise_cons] at h2'
    refine ⟨?_, fun x hx => (h1 x hx).ne, isPathIdx_of_gt h2⟩
    intro x hx hadj
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · rfl
    · have hxj : x < j := h2'.1 x hxt
      omega

/-- Sum decomposition over `indepSets G (S.erase (i, 0))` into leaves at `i` and tail sites. -/
private lemma sum_erase_head {d m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ Cat.catSites d m) (i : ℕ)
    (h : Finset (ℕ × ℕ) → ℝ) :
    ∑ A ∈ indepSets (Cat.catGraph d m) (S.erase (i, 0)), wtSet d A * h A =
      ∑ τ ∈ ((S.filter fun v => v.1 = i).erase (i, 0)).powerset,
        ∑ A_t ∈ indepSets (Cat.catGraph d m) (S.filter fun v => v.1 ≠ i),
          wtSet d τ * wtSet d A_t * h (τ ∪ A_t) := by
  set p₀ : ℕ × ℕ := (i, 0)
  set L₀ := (S.filter fun v => v.1 = i).erase p₀
  set St := S.filter fun v => v.1 ≠ i
  have hdisj : Disjoint L₀ St := by
    rw [disjoint_left]
    intro v hvL hvSt
    exact (mem_filter.mp hvSt).2 (mem_filter.mp (mem_of_mem_erase hvL)).2
  have hunion : L₀ ∪ St = S.erase p₀ := by
    ext v
    simp only [L₀, St, p₀, mem_union, mem_erase, mem_filter]
    constructor
    · rintro (⟨hne, hvS, _⟩ | ⟨hvS, hne⟩)
      · exact ⟨hne, hvS⟩
      · exact ⟨fun h => hne (congrArg Prod.fst h), hvS⟩
    · rintro ⟨hne, hvS⟩
      by_cases h1 : v.1 = i
      · exact Or.inl ⟨hne, hvS, h1⟩
      · exact Or.inr ⟨hvS, h1⟩
  have hLleaf : ∀ x ∈ L₀, x ∈ Cat.catSites d m ∧ x.1 = i ∧ x.2 ≠ 0 := by
    intro x hx
    rw [mem_erase, mem_filter] at hx
    exact ⟨hS hx.2.1, hx.2.2, fun h2 => hx.1 (Prod.ext hx.2.2 h2)⟩
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨τ, A_t⟩ hp
    rw [mem_product, mem_powerset] at hp
    obtain ⟨hτ, hAt⟩ := hp
    rw [SCAn.Poisson.mem_indepSets_iff] at hAt ⊢
    refine ⟨(union_subset_union hτ hAt.1).trans hunion.le, ?_⟩
    intro x hx y hy
    rw [mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain ⟨hxS, hx1, hx2⟩ := hLleaf x (hτ hx)
      obtain ⟨_, _, hy2⟩ := hLleaf y (hτ hy)
      rw [catGraph_adj_leaf hxS hx2]
      intro hxy; exact hy2 (congrArg Prod.snd hxy)
    · obtain ⟨hxS, hx1, hx2⟩ := hLleaf x (hτ hx)
      have hy1 : y.1 ≠ i := (mem_filter.mp (hAt.1 hy)).2
      rw [catGraph_adj_leaf hxS hx2]
      intro hxy; exact hy1 ((congrArg Prod.fst hxy).trans hx1)
    · obtain ⟨hyS, hy1, hy2⟩ := hLleaf y (hτ hy)
      have hx1 : x.1 ≠ i := (mem_filter.mp (hAt.1 hx)).2
      intro hadj
      have hxy := (catGraph_adj_leaf hyS hy2 x).mp hadj.symm
      exact hx1 ((congrArg Prod.fst hxy).trans hy1)
    · exact hAt.2 x hx y hy
  · rintro ⟨τ₁, A₁⟩ hp₁ ⟨τ₂, A₂⟩ hp₂ heq
    rw [mem_product, mem_powerset] at hp₁ hp₂
    have hA₁ : A₁ ⊆ St := ((SCAn.Poisson.mem_indepSets_iff _).1 hp₁.2).1
    have hA₂ : A₂ ⊆ St := ((SCAn.Poisson.mem_indepSets_iff _).1 hp₂.2).1
    have h1 : (τ₁ ∪ A₁) ∩ L₀ = τ₁ := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hp₁.1,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hA₁ hdisj.symm),
        union_empty]
    have h2 : (τ₂ ∪ A₂) ∩ L₀ = τ₂ := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hp₂.1,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hA₂ hdisj.symm),
        union_empty]
    have h3 : (τ₁ ∪ A₁) ∩ St = A₁ := by
      rw [union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hp₁.1 hdisj),
        empty_union, inter_eq_left.mpr hA₁]
    have h4 : (τ₂ ∪ A₂) ∩ St = A₂ := by
      rw [union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hp₂.1 hdisj),
        empty_union, inter_eq_left.mpr hA₂]
    exact Prod.ext (by rw [← h1, heq, h2]) (by rw [← h3, heq, h4])
  · intro A hA
    have hAS : A ⊆ L₀ ∪ St := hunion.symm ▸ ((SCAn.Poisson.mem_indepSets_iff _).1 hA).1
    refine ⟨(A ∩ L₀, A ∩ St), ?_, ?_⟩
    · rw [mem_product, mem_powerset]
      refine ⟨inter_subset_right, ?_⟩
      rw [SCAn.Poisson.mem_indepSets_iff]
      refine ⟨inter_subset_right, fun x hx y hy =>
        ((SCAn.Poisson.mem_indepSets_iff _).1 hA).2 x (mem_of_mem_inter_left hx) y
          (mem_of_mem_inter_left hy)⟩
    · rw [← inter_union_distrib_left, inter_eq_left.mpr hAS]
  · rintro ⟨τ, A_t⟩ hp
    rw [mem_product, mem_powerset] at hp
    have hAtS : A_t ⊆ St := ((SCAn.Poisson.mem_indepSets_iff _).1 hp.2).1
    have hdτ : Disjoint τ A_t := Disjoint.mono hp.1 hAtS hdisj
    simp only [wtSet, Finset.prod_union hdτ]

/-- Sum decomposition over `indepSets G S` by occupancy of `(i, 0)`. -/
private lemma sum_split_head {d m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ Cat.catSites d m) {i : ℕ}
    (hp₀ : (i, 0) ∈ S) (h : Finset (ℕ × ℕ) → ℝ) :
    ∑ A ∈ indepSets (Cat.catGraph d m) S, wtSet d A * h A =
      (∑ A ∈ indepSets (Cat.catGraph d m) (S.erase (i, 0)), wtSet d A * h A) +
      lamc d * ∑ A_t ∈ indepSets (Cat.catGraph d m)
        ((S.filter fun v => v.1 ≠ i).filter fun v => ¬ (Cat.catGraph d m).Adj (i, 0) v),
        wtSet d A_t * h (insert (i, 0) A_t) := by
  set p₀ : ℕ × ℕ := (i, 0)
  set St' := (S.filter fun v => v.1 ≠ i).filter fun v => ¬ (Cat.catGraph d m).Adj p₀ v
  rw [← Finset.sum_filter_add_sum_filter_not (indepSets (Cat.catGraph d m) S) (fun A => p₀ ∉ A)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A
    simp only [mem_filter, SCAn.Poisson.mem_indepSets_iff, subset_erase]
    tauto
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun A_t _ => insert p₀ A_t) ?_ ?_ ?_ ?_
    · intro A_t hAt
      rw [mem_filter]
      rw [SCAn.Poisson.mem_indepSets_iff] at hAt ⊢
      refine ⟨⟨insert_subset hp₀ (hAt.1.trans (by
        intro v hv; exact (mem_filter.mp (mem_filter.mp hv).1).1)), ?_⟩,
        not_not.mpr (mem_insert_self p₀ A_t)⟩
      intro x hx y hy hadj
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (Cat.catGraph d m).irrefl hadj
      · exact (mem_filter.mp (hAt.1 hy)).2 hadj
      · exact (mem_filter.mp (hAt.1 hx)).2 hadj.symm
      · exact hAt.2 x hx y hy hadj
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 : p₀ ∉ A₁ := fun hm =>
        (mem_filter.mp (mem_filter.mp (((SCAn.Poisson.mem_indepSets_iff _).1 hA₁).1 hm)).1).2 rfl
      have h2 : p₀ ∉ A₂ := fun hm =>
        (mem_filter.mp (mem_filter.mp (((SCAn.Poisson.mem_indepSets_iff _).1 hA₂).1 hm)).1).2 rfl
      have := congrArg (fun X => X.erase p₀) heq
      simpa [erase_insert h1, erase_insert h2] using this
    · intro A hA
      rw [mem_filter, not_not] at hA
      obtain ⟨hAind, hp₀A⟩ := hA
      refine ⟨A.erase p₀, ?_, insert_erase hp₀A⟩
      rw [SCAn.Poisson.mem_indepSets_iff] at hAind ⊢
      refine ⟨?_, fun x hx y hy => hAind.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
      intro v hv
      rw [mem_erase] at hv
      have hvS : v ∈ S := hAind.1 hv.2
      have hnadj : ¬ (Cat.catGraph d m).Adj p₀ v := hAind.2 p₀ hp₀A v hv.2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hvS, ?_⟩, hnadj⟩
      intro hv1
      have hv2 : v.2 ≠ 0 := fun h2 => hv.1 (Prod.ext hv1 h2)
      have hadj : (Cat.catGraph d m).Adj v p₀ :=
        (catGraph_adj_leaf (hS hvS) hv2 p₀).mpr (Prod.ext hv1.symm rfl)
      exact hnadj hadj.symm
    · intro A_t hAt
      have hnot : p₀ ∉ A_t := fun hm =>
        (mem_filter.mp (mem_filter.mp (((SCAn.Poisson.mem_indepSets_iff _).1 hAt).1 hm)).1).2 rfl
      simp only [wtSet, Finset.prod_insert hnot, Cat.catLam, p₀, ↓reduceIte]
      ring

/-- Main caterpillar induction: deleting the head pivot shifts the average by at most
`λ_c (d + 2) K`. -/
private lemma caterpillar_step {d m : ℕ} (hd : 2 ≤ d) :
    ∀ (ps : List ℕ), IsPathIdx ps →
      ∀ (S : Finset (ℕ × ℕ)), S ⊆ Cat.catSites d m → (∀ v ∈ S, v.1 ∈ ps) →
        ∀ (g : Finset (ℕ × ℕ) → ℝ) (K : ℝ), 0 ≤ K →
          (∀ A ∈ indepSets (Cat.catGraph d m) S, ∀ B ∈ indepSets (Cat.catGraph d m) S,
            (A \ B ∪ B \ A).card ≤ 1 → |g A - g B| ≤ K) →
          ∀ i : ℕ, ps.head? = some i →
            |wtAvg d m S g - wtAvg d m (S.erase (i, 0)) g| ≤ lamc d * ((d : ℝ) + 2) * K := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ _ _ _ _ _ i hi
    simp at hi
  | cons i₀ t ih =>
    intro hps S hS hSp g K hK hg i hi
    simp only [List.head?_cons, Option.some.injEq] at hi
    subst hi
    have hlam : 0 < lamc d := lamc_pos hd
    set p₀ : ℕ × ℕ := (i₀, 0)
    by_cases hp₀ : p₀ ∈ S
    · set L₀ := (S.filter fun v => v.1 = i₀).erase p₀
      set St := S.filter fun v => v.1 ≠ i₀
      set St' := St.filter fun v => ¬ (Cat.catGraph d m).Adj p₀ v
      set WL : ℝ := ∑ τ ∈ L₀.powerset, wtSet d τ
      set Z0 : ℝ := wtZ d m (S.erase p₀)
      set Zt : ℝ := wtZ d m St
      set Zt' : ℝ := wtZ d m St'
      set Z1 : ℝ := lamc d * Zt'
      set Z : ℝ := wtZ d m S
      have hZ0pos : 0 < Z0 := wtZ_pos hd m (S.erase p₀)
      have hZtpos : 0 < Zt := wtZ_pos hd m St
      have hZt'pos : 0 < Zt' := wtZ_pos hd m St'
      have hZ1pos : 0 < Z1 := mul_pos hlam hZt'pos
      have hZpos : 0 < Z := wtZ_pos hd m S
      have hWLge : (1 : ℝ) ≤ WL := by
        have h1 : wtSet d ∅ ≤ ∑ τ ∈ L₀.powerset, wtSet d τ :=
          Finset.single_le_sum (fun τ _ => (wtSet_pos hd τ).le) (mem_powerset.mpr (empty_subset _))
        simpa [wtSet, WL] using h1
      have hWLpos : 0 < WL := lt_of_lt_of_le one_pos hWLge
      -- Partition function identities
      have hZ0eq : Z0 = WL * Zt := by
        have := sum_erase_head hS i₀ (fun _ => (1 : ℝ))
        simp only [mul_one] at this
        change Z0 = _
        unfold Z0 wtZ
        rw [this]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        rfl
      have hZeq : Z = Z0 + Z1 := by
        have := sum_split_head hS hp₀ (fun _ => (1 : ℝ))
        simp only [mul_one] at this
        exact this
      -- Bound `Z1 / Z ≤ λ_c / (1 + λ_c)`
      have hZt'le : Zt' ≤ Zt := wtZ_mono hd m (filter_subset _ _)
      have hZ1le : Z1 ≤ lamc d * Z0 := by
        have hZt_le_Z0 : Zt ≤ Z0 := by
          rw [hZ0eq]
          exact le_mul_of_one_le_left hZtpos.le hWLge
        exact mul_le_mul_of_nonneg_left (le_trans hZt'le hZt_le_Z0) hlam.le
      have hprob_le : Z1 / Z ≤ lamc d / (1 + lamc d) := by
        rw [hZeq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hprob_nn : 0 ≤ Z1 / Z := div_nonneg hZ1pos.le hZpos.le
      -- Expectations
      set E0 : ℝ := wtAvg d m (S.erase p₀) g
      set E1 : ℝ := wtAvg d m St' (fun A_t => g (insert p₀ A_t))
      set Et : ℝ := wtAvg d m St g
      set Et' : ℝ := wtAvg d m St' g
      have hdiff : wtAvg d m S g - E0 = (Z1 / Z) * (E1 - E0) := by
        have hsum := sum_split_head hS hp₀ g
        have hwtS : wtSum d m S g = Z0 * E0 + Z1 * E1 := by
          unfold wtSum E0 E1 wtAvg wtSum Z0 Z1 Zt'
          rw [hsum]
          have h1 : wtZ d m (S.erase p₀) ≠ 0 := hZ0pos.ne'
          have h2 : wtZ d m St' ≠ 0 := hZt'pos.ne'
          field_simp
          rfl
        show wtSum d m S g / Z - E0 = (Z1 / Z) * (E1 - E0)
        rw [hwtS, hZeq]
        have h3 : Z0 + Z1 ≠ 0 := by linarith
        field_simp
        ring
      -- Piece 1: `|E1 - Et'| ≤ K`
      have hP1 : |E1 - Et'| ≤ K := by
        refine wtAvg_sub_le hd St' (fun A_t => g (insert p₀ A_t)) g fun A_t hAt => ?_
        have hSt'sub : St' ⊆ S :=
          (filter_subset _ _).trans (filter_subset _ _)
        have hAtS : A_t ∈ indepSets (Cat.catGraph d m) S := indepSets_mono hSt'sub hAt
        have hinsS : insert p₀ A_t ∈ indepSets (Cat.catGraph d m) S := by
          rw [SCAn.Poisson.mem_indepSets_iff] at hAt ⊢
          refine ⟨insert_subset hp₀ (hAt.1.trans hSt'sub), ?_⟩
          intro x hx y hy hadj
          rw [mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (Cat.catGraph d m).irrefl hadj
          · exact (mem_filter.mp (hAt.1 hy)).2 hadj
          · exact (mem_filter.mp (hAt.1 hx)).2 hadj.symm
          · exact hAt.2 x hx y hy hadj
        have hflip : (insert p₀ A_t \ A_t ∪ A_t \ insert p₀ A_t).card ≤ 1 := by
          have hsub : insert p₀ A_t \ A_t ∪ A_t \ insert p₀ A_t ⊆ {p₀} := by
            intro z hz
            rw [mem_union, mem_sdiff, mem_sdiff] at hz
            rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
            · rw [mem_insert] at hz1
              rcases hz1 with rfl | hz1
              · exact mem_singleton_self _
              · exact absurd hz1 hz2
            · exact absurd (mem_insert_of_mem hz1) hz2
          exact le_trans (card_le_card hsub) (by simp)
        exact hg _ hinsS _ hAtS hflip
      -- Piece 2: `|Et - E0| ≤ (d + 1) * K`
      have hP2 : |Et - E0| ≤ ((d : ℝ) + 1) * K := by
        have hnum : Et - E0 =
            (∑ τ ∈ L₀.powerset, ∑ A_t ∈ indepSets (Cat.catGraph d m) St,
              wtSet d τ * wtSet d A_t * (g A_t - g (τ ∪ A_t))) / (WL * Zt) := by
          have hE0sum := sum_erase_head hS i₀ g
          have hEtsum : WL * wtSum d m St g =
              ∑ τ ∈ L₀.powerset, ∑ A_t ∈ indepSets (Cat.catGraph d m) St,
                wtSet d τ * wtSet d A_t * g A_t := by
            unfold WL wtSum
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A_t _ => by ring
          have hE0eq : E0 = wtSum d m (S.erase p₀) g / (WL * Zt) := by
            unfold E0 wtAvg; rw [← hZ0eq]
          have hEteq : Et = (WL * wtSum d m St g) / (WL * Zt) := by
            unfold Et wtAvg Zt
            rw [mul_div_mul_left _ _ hWLpos.ne']
          rw [hEteq, hE0eq, ← sub_div, hEtsum, show wtSum d m (S.erase p₀) g = _ from hE0sum]
          congr 1
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun A_t _ => by ring
        rw [hnum, abs_div, abs_of_pos (mul_pos hWLpos hZtpos),
          div_le_iff₀ (mul_pos hWLpos hZtpos)]
        have hterm : ∀ τ ∈ L₀.powerset, ∀ A_t ∈ indepSets (Cat.catGraph d m) St,
            |g A_t - g (τ ∪ A_t)| ≤ ((d : ℝ) + 1) * K := by
          intro τ hτ A_t hAt
          rw [mem_powerset] at hτ
          have hdisj : Disjoint L₀ St := by
            rw [disjoint_left]
            intro v hvL hvSt
            exact (mem_filter.mp hvSt).2 (mem_filter.mp (mem_of_mem_erase hvL)).2
          have hmemU : τ ∪ A_t ∈ indepSets (Cat.catGraph d m) S := by
            rw [SCAn.Poisson.mem_indepSets_iff] at hAt ⊢
            refine ⟨union_subset (hτ.trans ((erase_subset _ _).trans (filter_subset _ _)))
              (hAt.1.trans (filter_subset _ _)), ?_⟩
            intro x hx y hy
            rw [mem_union] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · have hxL := hτ hx; have hyL := hτ hy
              rw [mem_erase, mem_filter] at hxL hyL
              have hx2 : x.2 ≠ 0 := fun h2 => hxL.1 (Prod.ext hxL.2.2 h2)
              have hy2 : y.2 ≠ 0 := fun h2 => hyL.1 (Prod.ext hyL.2.2 h2)
              rw [catGraph_adj_leaf (hS hxL.2.1) hx2]
              intro hxy; exact hy2 (congrArg Prod.snd hxy)
            · have hxL := hτ hx
              rw [mem_erase, mem_filter] at hxL
              have hx2 : x.2 ≠ 0 := fun h2 => hxL.1 (Prod.ext hxL.2.2 h2)
              have hy1 : y.1 ≠ i₀ := (mem_filter.mp (hAt.1 hy)).2
              rw [catGraph_adj_leaf (hS hxL.2.1) hx2]
              intro hxy; exact hy1 ((congrArg Prod.fst hxy).trans hxL.2.2)
            · have hyL := hτ hy
              rw [mem_erase, mem_filter] at hyL
              have hy2 : y.2 ≠ 0 := fun h2 => hyL.1 (Prod.ext hyL.2.2 h2)
              have hx1 : x.1 ≠ i₀ := (mem_filter.mp (hAt.1 hx)).2
              intro hadj
              have hxy := (catGraph_adj_leaf (hS hyL.2.1) hy2 x).mp hadj.symm
              exact hx1 ((congrArg Prod.fst hxy).trans hyL.2.2)
            · exact hAt.2 x hx y hy
          have hstep := wt_lip_sub hg ((τ ∪ A_t) \ A_t).card (τ ∪ A_t) A_t hmemU
            subset_union_right rfl
          have hcard : ((τ ∪ A_t) \ A_t).card ≤ d + 1 := by
            calc ((τ ∪ A_t) \ A_t).card ≤ τ.card := card_le_card (by
                  intro z hz; rw [mem_sdiff, mem_union] at hz; tauto)
              _ ≤ L₀.card := card_le_card hτ
              _ ≤ d + 1 := leaf_card_le hS i₀
          have hcardR : (((τ ∪ A_t) \ A_t).card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard
          rw [abs_sub_comm]
          exact le_trans hstep (mul_le_mul_of_nonneg_right hcardR hK)
        calc |∑ τ ∈ L₀.powerset, ∑ A_t ∈ indepSets (Cat.catGraph d m) St,
                wtSet d τ * wtSet d A_t * (g A_t - g (τ ∪ A_t))|
            ≤ ∑ τ ∈ L₀.powerset, |∑ A_t ∈ indepSets (Cat.catGraph d m) St,
                wtSet d τ * wtSet d A_t * (g A_t - g (τ ∪ A_t))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ τ ∈ L₀.powerset, ∑ A_t ∈ indepSets (Cat.catGraph d m) St,
                |wtSet d τ * wtSet d A_t * (g A_t - g (τ ∪ A_t))| :=
              Finset.sum_le_sum fun τ _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ τ ∈ L₀.powerset, ∑ A_t ∈ indepSets (Cat.catGraph d m) St,
                wtSet d τ * wtSet d A_t * |g A_t - g (τ ∪ A_t)| := by
              refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun A_t _ => ?_
              rw [abs_mul, abs_of_pos (mul_pos (wtSet_pos hd τ) (wtSet_pos hd A_t))]
          _ ≤ ∑ τ ∈ L₀.powerset, ∑ A_t ∈ indepSets (Cat.catGraph d m) St,
                wtSet d τ * wtSet d A_t * (((d : ℝ) + 1) * K) :=
              Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun A_t hAt =>
                mul_le_mul_of_nonneg_left (hterm τ hτ A_t hAt)
                  (mul_pos (wtSet_pos hd τ) (wtSet_pos hd A_t)).le
          _ = ((d : ℝ) + 1) * K * (WL * Zt) := by
              unfold WL Zt wtZ
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul]
              ring
      -- Piece 3: `|Et' - Et| ≤ λ_c (d + 2) K`
      have hP3 : |Et' - Et| ≤ lamc d * ((d : ℝ) + 2) * K := by
        obtain ⟨hps1, _, hpst⟩ := hps
        have hStsub : St ⊆ S := filter_subset _ _
        have hStp : ∀ v ∈ St, v.1 ∈ t := by
          intro v hv
          rw [mem_filter] at hv
          have hmem := hSp v hv.1
          rw [List.mem_cons] at hmem
          exact hmem.resolve_left hv.2
        cases ht : t with
        | nil =>
          have hSt_eq : St' = St := by
            ext v
            simp only [St', mem_filter, and_iff_left_iff_imp]
            intro hv
            have := hStp v hv
            rw [ht] at this
            simp at this
          unfold Et' Et
          rw [hSt_eq, sub_self, abs_zero]
          positivity
        | cons j t' =>
          have hadj_uniq : ∀ v ∈ St, (Cat.catGraph d m).Adj p₀ v → v = (j, 0) := by
            intro v hv hadj
            have hv1ne : p₀.1 ≠ v.1 := Ne.symm (mem_filter.mp hv).2
            obtain ⟨_, hv2, hvstep⟩ := catGraph_adj_of_fst_ne hadj hv1ne
            have hvt : v.1 ∈ t := hStp v hv
            have hhead := hps1 v.1 hvt hvstep
            rw [ht] at hhead
            simp only [List.head?_cons, Option.some.injEq] at hhead
            exact Prod.ext hhead.symm hv2
          by_cases hj : (Cat.catGraph d m).Adj p₀ (j, 0)
          · have hSt_eq : St' = St.erase (j, 0) := by
              ext v
              simp only [St', mem_filter, mem_erase]
              constructor
              · rintro ⟨hv, hnadj⟩
                exact ⟨fun h => hnadj (h ▸ hj), hv⟩
              · rintro ⟨hne, hv⟩
                exact ⟨hv, fun hadj => hne (hadj_uniq v hv hadj)⟩
            have hih := ih hpst St (hStsub.trans hS) hStp g K hK
              (fun A hA B hB => hg A (indepSets_mono hStsub hA) B (indepSets_mono hStsub hB))
              j (by rw [ht]; rfl)
            unfold Et' Et
            rw [hSt_eq, abs_sub_comm]
            exact hih
          · have hSt_eq : St' = St := by
              ext v
              simp only [St', mem_filter, and_iff_left_iff_imp]
              intro hv hadj
              exact hj (hadj_uniq v hv hadj ▸ hadj)
            unfold Et' Et
            rw [hSt_eq, sub_self, abs_zero]
            positivity
      -- Combine the three pieces
      have hE10 : |E1 - E0| ≤ (1 + lamc d) * ((d : ℝ) + 2) * K := by
        calc |E1 - E0| = |(E1 - Et') + (Et' - Et) + (Et - E0)| := by ring_nf
          _ ≤ |(E1 - Et') + (Et' - Et)| + |Et - E0| := abs_add_le _ _
          _ ≤ |E1 - Et'| + |Et' - Et| + |Et - E0| := by linarith [abs_add_le (E1 - Et') (Et' - Et)]
          _ ≤ K + lamc d * ((d : ℝ) + 2) * K + ((d : ℝ) + 1) * K := by linarith
          _ = (1 + lamc d) * ((d : ℝ) + 2) * K := by ring
      rw [hdiff, abs_mul, abs_of_nonneg hprob_nn]
      calc (Z1 / Z) * |E1 - E0|
          ≤ (lamc d / (1 + lamc d)) * ((1 + lamc d) * ((d : ℝ) + 2) * K) :=
            mul_le_mul hprob_le hE10 (abs_nonneg _) (by positivity)
        _ = lamc d * ((d : ℝ) + 2) * K := by
            have h1l : (1 : ℝ) + lamc d ≠ 0 := by linarith
            field_simp
    · rw [erase_eq_of_notMem hp₀, sub_self, abs_zero]
      positivity

/-! ### 4. Bridge from `Cat.catPB` to `wtAvg` -/

private lemma catPB_eq_wtAvg {d m : ℕ} (hd : 2 ≤ d) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    (f : Cat.CatΩ d m D → ℝ) (I₀ : Cat.CatΩ d m D) :
    Cat.catPB d m D L a f I₀ =
      wtAvg d m
        ((Cat.blkSites d m L a ∩ Cat.catFree d m D).filter
          fun v => ∀ u ∈ I₀.1 \ Cat.blkSites d m L a, ¬ (Cat.catGraph d m).Adj v u)
        (fun A => SCAn.Poisson.gExt (Cat.catGraph d m) f (A ∪ (I₀.1 \ Cat.blkSites d m L a))) := by
  set B := Cat.blkSites d m L a
  set E₀ := I₀.1 \ B
  set S₀ := (B ∩ Cat.catFree d m D).filter fun v => ∀ u ∈ E₀, ¬ (Cat.catGraph d m).Adj v u
  have hI₀ind := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 I₀.2
  have hE₀sub : E₀ ⊆ Cat.catFree d m D := sdiff_subset.trans hI₀ind.1
  have hE₀ind : IsIndep (Cat.catGraph d m) E₀ := fun x hx y hy =>
    hI₀ind.2 x (sdiff_subset hx) y (sdiff_subset hy)
  have hdisj_S₀ : Disjoint S₀ E₀ := by
    rw [disjoint_left]
    intro v hvS hvE
    exact (mem_sdiff.mp hvE).2 (mem_inter.mp (mem_filter.mp hvS).1).1
  have hsum_trans : ∀ F : Finset (ℕ × ℕ) → ℝ,
      ∑ K' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I₀, Cat.catWt d m D K' * F K'.1 =
        wtSet d E₀ * ∑ A ∈ indepSets (Cat.catGraph d m) S₀, wtSet d A * F (A ∪ E₀) := by
    intro F
    rw [Finset.mul_sum]
    symm
    have hmemU : ∀ A ∈ indepSets (Cat.catGraph d m) S₀,
        A ∪ E₀ ∈ indepSets (Cat.catGraph d m) (Cat.catFree d m D) := by
      intro A hA
      rw [SCAn.Poisson.mem_indepSets_iff] at hA ⊢
      refine ⟨union_subset (hA.1.trans (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2)) hE₀sub,
        ?_⟩
      intro x hx y hy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hA.2 x hx y hy
      · exact (mem_filter.mp (hA.1 hx)).2 y hy
      · intro hadj; exact (mem_filter.mp (hA.1 hy)).2 x hx hadj.symm
      · exact hE₀ind x hx y hy
    refine Finset.sum_bij (fun A hA => (⟨A ∪ E₀, hmemU A hA⟩ : Cat.CatΩ d m D)) ?_ ?_ ?_ ?_
    · intro A hA
      rw [SCAn.Poisson.mem_cls]
      show E₀ = (A ∪ E₀) \ B
      have hAB : A ⊆ B := ((SCAn.Poisson.mem_indepSets_iff _).1 hA).1.trans
        (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1)
      ext v
      simp only [E₀, mem_sdiff, mem_union]
      constructor
      · intro hv; exact ⟨Or.inr hv, hv.2⟩
      · rintro ⟨hvA | hvE, hvB⟩
        · exact absurd (hAB hvA) hvB
        · exact hvE
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 : A₁ ∪ E₀ = A₂ ∪ E₀ := congrArg Subtype.val heq
      have hA₁B : A₁ ⊆ B := ((SCAn.Poisson.mem_indepSets_iff _).1 hA₁).1.trans
        (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1)
      have hA₂B : A₂ ⊆ B := ((SCAn.Poisson.mem_indepSets_iff _).1 hA₂).1.trans
        (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1)
      have hEB : Disjoint E₀ B := sdiff_disjoint
      have hEB_eq : E₀ ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hEB
      have e1 : (A₁ ∪ E₀) ∩ B = A₁ := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hA₁B, hEB_eq, union_empty]
      have e2 : (A₂ ∪ E₀) ∩ B = A₂ := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hA₂B, hEB_eq, union_empty]
      rw [← e1, h1, e2]
    · intro K' hK'
      rw [SCAn.Poisson.mem_cls] at hK'
      have hK'E : K'.1 \ B = E₀ := hK'.symm
      have hK'ind := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 K'.2
      have hA : K'.1 ∩ B ∈ indepSets (Cat.catGraph d m) S₀ := by
        rw [SCAn.Poisson.mem_indepSets_iff]
        refine ⟨?_, fun x hx y hy =>
          hK'ind.2 x (mem_of_mem_inter_left hx) y (mem_of_mem_inter_left hy)⟩
        intro v hv
        rw [mem_inter] at hv
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨hv.2, hK'ind.1 hv.1⟩, fun u hu => ?_⟩
        rw [← hK'E] at hu
        exact hK'ind.2 v hv.1 u (sdiff_subset hu)
      refine ⟨K'.1 ∩ B, hA, Subtype.ext ?_⟩
      show (K'.1 ∩ B) ∪ E₀ = K'.1
      rw [← hK'E, union_comm, Finset.sdiff_union_inter]
    · intro A hA
      have hdisjA : Disjoint A E₀ :=
        Finset.disjoint_of_subset_left ((SCAn.Poisson.mem_indepSets_iff _).1 hA).1 hdisj_S₀
      show wtSet d E₀ * (wtSet d A * F (A ∪ E₀)) =
        Cat.catWt d m D ⟨A ∪ E₀, hmemU A hA⟩ * F (A ∪ E₀)
      have hwt : Cat.catWt d m D ⟨A ∪ E₀, hmemU A hA⟩ = wtSet d A * wtSet d E₀ := by
        unfold Cat.catWt SCAn.Poisson.hcWt wtSet
        exact Finset.prod_union hdisjA
      rw [hwt]; ring
  have hden : ∑ K' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I₀, Cat.catWt d m D K' =
      wtSet d E₀ * wtZ d m S₀ := by
    have := hsum_trans (fun _ => (1 : ℝ))
    simpa [wtZ] using this
  have hnum : ∑ K' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I₀, Cat.catWt d m D K' * f K' =
      wtSet d E₀ * wtSum d m S₀ (fun A => SCAn.Poisson.gExt (Cat.catGraph d m) f (A ∪ E₀)) := by
    have := hsum_trans (SCAn.Poisson.gExt (Cat.catGraph d m) f)
    have hfg : ∀ K' : Cat.CatΩ d m D, SCAn.Poisson.gExt (Cat.catGraph d m) f K'.1 = f K' :=
      fun K' => by simp [SCAn.Poisson.gExt, K'.2]
    simpa [hfg, wtSum] using this
  unfold Cat.catPB wtAvg
  rw [SCAn.Poisson.condExp_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [hden, hnum]
  have hE0ne : wtSet d E₀ ≠ 0 := (wtSet_pos hd E₀).ne'
  have hZne : wtZ d m S₀ ≠ 0 := (wtZ_pos hd m S₀).ne'
  field_simp

/-! ### 5. Directed case and main theorem -/

private lemma range'_pairwise_lt : ∀ (s n : ℕ), (List.range' s n).Pairwise (· < ·)
  | _, 0 => List.Pairwise.nil
  | s, n + 1 => by
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨fun x hx => ?_, range'_pairwise_lt (s + 1) n⟩
    rw [List.mem_range'] at hx
    omega

private lemma range'_reverse_head? (s k : ℕ) :
    (List.range' s (k + 1)).reverse.head? = some (s + k) := by
  rw [List.range'_concat, List.reverse_append]
  simp

private lemma w4_pb_adj_one {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    (f : Cat.CatΩ d m D → ℝ) (K : ℝ) (hf : Cat.LipLe f K) (I J : Cat.CatΩ d m D) (z : ℕ × ℕ)
    (hzI : z ∈ I.1) (hIJ : I.1 = insert z J.1)
    (hzB : z ∉ Cat.blkSites d m L a) :
    |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤ (1 + lamc d * ((d : ℝ) + 2)) * K := by
  have hK : 0 ≤ K := by
    have := hf I I (by simp)
    simpa using this
  set B := Cat.blkSites d m L a
  set E := J.1 \ B
  set EI := I.1 \ B
  have hEI : EI = insert z E := by
    show (I.1 \ B) = insert z (J.1 \ B)
    rw [hIJ, insert_sdiff_of_notMem _ hzB]
  set SB := (B ∩ Cat.catFree d m D).filter fun v => ∀ u ∈ E, ¬ (Cat.catGraph d m).Adj v u
  set SBI := (B ∩ Cat.catFree d m D).filter fun v => ∀ u ∈ EI, ¬ (Cat.catGraph d m).Adj v u
  have hSBI_eq : SBI = SB.filter fun v => ¬ (Cat.catGraph d m).Adj v z := by
    ext v
    simp only [SBI, SB, hEI, mem_filter, mem_insert, forall_eq_or_imp]
    tauto
  have hSBI_sub : SBI ⊆ SB := hSBI_eq ▸ filter_subset _ _
  set gI : Finset (ℕ × ℕ) → ℝ := fun A => SCAn.Poisson.gExt (Cat.catGraph d m) f (A ∪ EI)
  set gJ : Finset (ℕ × ℕ) → ℝ := fun A => SCAn.Poisson.gExt (Cat.catGraph d m) f (A ∪ E)
  rw [catPB_eq_wtAvg hd D L a f I, catPB_eq_wtAvg hd D L a f J]
  change |wtAvg d m SBI gI - wtAvg d m SB gJ| ≤ _
  -- Helper: `A ∪ E` and `A ∪ EI` are independent subsets of `catFree`
  have hIind := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 I.2
  have hJind := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 J.2
  have hE_mem : ∀ A ∈ indepSets (Cat.catGraph d m) SB,
      A ∪ E ∈ indepSets (Cat.catGraph d m) (Cat.catFree d m D) := by
    intro A hA
    rw [SCAn.Poisson.mem_indepSets_iff] at hA ⊢
    refine ⟨union_subset (hA.1.trans (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2))
      (sdiff_subset.trans hJind.1), ?_⟩
    intro x hx y hy
    rw [mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hA.2 x hx y hy
    · exact (mem_filter.mp (hA.1 hx)).2 y hy
    · intro hadj; exact (mem_filter.mp (hA.1 hy)).2 x hx hadj.symm
    · exact hJind.2 x (sdiff_subset hx) y (sdiff_subset hy)
  have hEI_mem : ∀ A ∈ indepSets (Cat.catGraph d m) SBI,
      A ∪ EI ∈ indepSets (Cat.catGraph d m) (Cat.catFree d m D) := by
    intro A hA
    rw [SCAn.Poisson.mem_indepSets_iff] at hA ⊢
    refine ⟨union_subset (hA.1.trans (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2))
      (sdiff_subset.trans hIind.1), ?_⟩
    intro x hx y hy
    rw [mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hA.2 x hx y hy
    · exact (mem_filter.mp (hA.1 hx)).2 y hy
    · intro hadj; exact (mem_filter.mp (hA.1 hy)).2 x hx hadj.symm
    · exact hIind.2 x (sdiff_subset hx) y (sdiff_subset hy)
  -- First piece: same block law `SBI`, exterior flipped at `z`
  have hTerm1 : |wtAvg d m SBI gI - wtAvg d m SBI gJ| ≤ K := by
    refine wtAvg_sub_le hd SBI gI gJ fun A hA => ?_
    have h1 := hEI_mem A hA
    have h2 := hE_mem A (indepSets_mono hSBI_sub hA)
    simp only [gI, gJ, SCAn.Poisson.gExt, h1, h2, ↓reduceDIte]
    refine hf ⟨A ∪ EI, h1⟩ ⟨A ∪ E, h2⟩ ?_
    have hsub : (A ∪ EI) \ (A ∪ E) ∪ (A ∪ E) \ (A ∪ EI) ⊆ {z} := by
      intro x hx
      rw [hEI, mem_union, mem_sdiff, mem_sdiff] at hx
      simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
      tauto
    exact le_trans (card_le_card hsub) (by simp)
  -- `gJ` is `K`-Lipschitz on `indepSets G SB`
  have hgJ_lip : ∀ A ∈ indepSets (Cat.catGraph d m) SB, ∀ A' ∈ indepSets (Cat.catGraph d m) SB,
      (A \ A' ∪ A' \ A).card ≤ 1 → |gJ A - gJ A'| ≤ K := by
    intro A hA A' hA' hcard
    have h1 := hE_mem A hA
    have h2 := hE_mem A' hA'
    simp only [gJ, SCAn.Poisson.gExt, h1, h2, ↓reduceDIte]
    refine hf ⟨A ∪ E, h1⟩ ⟨A' ∪ E, h2⟩ ?_
    have hsub : (A ∪ E) \ (A' ∪ E) ∪ (A' ∪ E) \ (A ∪ E) ⊆ A \ A' ∪ A' \ A := by
      intro x hx
      simp only [mem_union, mem_sdiff] at hx ⊢
      tauto
    exact le_trans (card_le_card hsub) hcard
  -- Second piece: comparing `SBI` and `SB` via caterpillar peeling
  have hTerm2 : |wtAvg d m SBI gJ - wtAvg d m SB gJ| ≤ lamc d * ((d : ℝ) + 2) * K := by
    have hSB_sites : SB ⊆ Cat.catSites d m := fun v hv =>
      (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hv).1).2).1
    have hSB_B : SB ⊆ B := fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1
    by_cases hadj_ex : ∃ b ∈ SB, (Cat.catGraph d m).Adj b z
    · obtain ⟨b, hbSB, hbz⟩ := hadj_ex
      have hbB : b ∈ B := hSB_B hbSB
      have hbB' : b ∈ Cat.catSites d m ∧ b.1 ≤ a ∧ a < b.1 + L := by
        simpa [B, Cat.blkSites] using hbB
      have hzS : z ∈ Cat.catSites d m := (mem_sdiff.mp (hIind.1 hzI)).1
      have hzlt : z.1 < m := catSites_fst_lt hzS
      have hblt : b.1 < m := catSites_fst_lt hbB'.1
      have hL1 : 1 ≤ L := by omega
      set lo := a + 1 - L
      set hi := min (a + 1) m
      have hB_range : ∀ v ∈ SB, lo ≤ v.1 ∧ v.1 < hi := by
        intro v hv
        have hvB : v ∈ B := hSB_B hv
        have hvB' : v ∈ Cat.catSites d m ∧ v.1 ≤ a ∧ a < v.1 + L := by
          simpa [B, Cat.blkSites] using hvB
        have hvlt : v.1 < m := catSites_fst_lt hvB'.1
        omega
      have hlo_hi : lo < hi := by
        have := hB_range b hbSB; omega
      have hz_out : z.1 < lo ∨ hi ≤ z.1 := by
        by_contra hnot
        push Not at hnot
        apply hzB
        simp only [B, Cat.blkSites, mem_filter]
        exact ⟨hzS, by omega, by omega⟩
      rcases hz_out with hz_left | hz_right
      · have huniq : ∀ v ∈ SB, (Cat.catGraph d m).Adj v z → v = (lo, 0) := by
          intro v hv hvz
          have hvr := hB_range v hv
          have hvne : v.1 ≠ z.1 := by omega
          obtain ⟨hv2, _, hvstep⟩ := catGraph_adj_of_fst_ne hvz hvne
          exact Prod.ext (by omega) hv2
        have hbloeq : b = (lo, 0) := huniq b hbSB hbz
        have hSBI_erase : SBI = SB.erase (lo, 0) := by
          rw [hSBI_eq]
          ext v
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hv, hnadj⟩
            exact ⟨fun h => hnadj (h ▸ hbloeq ▸ hbz), hv⟩
          · rintro ⟨hne, hv⟩
            exact ⟨hv, fun hadj => hne (huniq v hv hadj)⟩
        set ps := List.range' lo (hi - lo)
        have hps : IsPathIdx ps := isPathIdx_of_lt (range'_pairwise_lt lo (hi - lo))
        have hSB_ps : ∀ v ∈ SB, v.1 ∈ ps := by
          intro v hv
          have := hB_range v hv
          rw [List.mem_range'_1]
          exact ⟨by omega, by omega⟩
        have hhead : ps.head? = some lo := by
          obtain ⟨k, hk⟩ : ∃ k, hi - lo = k + 1 := ⟨hi - lo - 1, by omega⟩
          simp [ps, hk, List.range'_succ]
        rw [hSBI_erase, abs_sub_comm]
        exact caterpillar_step hd ps hps SB hSB_sites hSB_ps gJ K hK hgJ_lip lo hhead
      · have huniq : ∀ v ∈ SB, (Cat.catGraph d m).Adj v z → v = (hi - 1, 0) := by
          intro v hv hvz
          have hvr := hB_range v hv
          have hvne : v.1 ≠ z.1 := by omega
          obtain ⟨hv2, _, hvstep⟩ := catGraph_adj_of_fst_ne hvz hvne
          exact Prod.ext (by omega) hv2
        have hbhieq : b = (hi - 1, 0) := huniq b hbSB hbz
        have hSBI_erase : SBI = SB.erase (hi - 1, 0) := by
          rw [hSBI_eq]
          ext v
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hv, hnadj⟩
            exact ⟨fun h => hnadj (h ▸ hbhieq ▸ hbz), hv⟩
          · rintro ⟨hne, hv⟩
            exact ⟨hv, fun hadj => hne (huniq v hv hadj)⟩
        set ps := (List.range' lo (hi - lo)).reverse
        have hps : IsPathIdx ps := isPathIdx_of_gt <| by
          rw [List.pairwise_reverse]
          exact range'_pairwise_lt lo (hi - lo)
        have hSB_ps : ∀ v ∈ SB, v.1 ∈ ps := by
          intro v hv
          have := hB_range v hv
          rw [List.mem_reverse, List.mem_range'_1]
          exact ⟨by omega, by omega⟩
        have hhead : ps.head? = some (hi - 1) := by
          obtain ⟨k, hk⟩ : ∃ k, hi - lo = k + 1 := ⟨hi - lo - 1, by omega⟩
          have h1 : ps.head? = some (lo + k) := by
            simp only [ps, hk]; exact range'_reverse_head? lo k
          rw [h1]; congr 1; omega
        rw [hSBI_erase, abs_sub_comm]
        exact caterpillar_step hd ps hps SB hSB_sites hSB_ps gJ K hK hgJ_lip (hi - 1) hhead
    · push Not at hadj_ex
      have hSBI_same : SBI = SB := by
        rw [hSBI_eq]
        ext v
        simp only [mem_filter, and_iff_left_iff_imp]
        exact hadj_ex v
      rw [hSBI_same, sub_self, abs_zero]
      have := lamc_pos hd
      positivity
  calc |wtAvg d m SBI gI - wtAvg d m SB gJ|
      = |(wtAvg d m SBI gI - wtAvg d m SBI gJ) + (wtAvg d m SBI gJ - wtAvg d m SB gJ)| := by
        ring_nf
    _ ≤ |wtAvg d m SBI gI - wtAvg d m SBI gJ| + |wtAvg d m SBI gJ - wtAvg d m SB gJ| :=
        abs_add_le _ _
    _ ≤ K + lamc d * ((d : ℝ) + 2) * K := add_le_add hTerm1 hTerm2
    _ = (1 + lamc d * ((d : ℝ) + 2)) * K := by ring

/-- **W4-PB-ADJ** (`CritFPTAS/SCWordsNodes.lean:277`, `proof/words.md:43`). -/
theorem w4_pb_adj_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ) (f : Cat.CatΩ d m D → ℝ) (K : ℝ),
      Cat.LipLe f K → ∀ (I J : Cat.CatΩ d m D) (z : ℕ × ℕ), I.1 \ J.1 ∪ J.1 \ I.1 = {z} →
        z ∉ Cat.blkSites d m L a →
          |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤ (1 + Cd) * K := by
  refine ⟨lamc d * ((d : ℝ) + 2), by have := lamc_pos hd; positivity, ?_⟩
  intro m D L a f K hf I J z hIJ hzB
  have hzmem : z ∈ I.1 \ J.1 ∪ J.1 \ I.1 := hIJ ▸ mem_singleton_self z
  rw [mem_union] at hzmem
  rcases hzmem with hz | hz
  · obtain ⟨hzI, _⟩ := mem_sdiff.mp hz
    have hIeq : I.1 = insert z J.1 := by
      ext x
      rw [mem_insert]
      by_cases hx : x = z
      · subst hx; simp [hzI]
      · have h1 : x ∉ I.1 \ J.1 ∪ J.1 \ I.1 := by rw [hIJ, mem_singleton]; exact hx
        simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at h1
        exact ⟨fun hxI => Or.inr (h1.1 hxI), fun h => h.elim (fun he => absurd he hx) h1.2⟩
    exact w4_pb_adj_one hd m D L a f K hf I J z hzI hIeq hzB
  · obtain ⟨hzJ, _⟩ := mem_sdiff.mp hz
    have hJeq : J.1 = insert z I.1 := by
      ext x
      rw [mem_insert]
      by_cases hx : x = z
      · subst hx; simp [hzJ]
      · have h1 : x ∉ I.1 \ J.1 ∪ J.1 \ I.1 := by rw [hIJ, mem_singleton]; exact hx
        simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at h1
        exact ⟨fun hxJ => Or.inr (h1.2 hxJ), fun h => h.elim (fun he => absurd he hx) h1.1⟩
    rw [abs_sub_comm]
    exact w4_pb_adj_one hd m D L a f K hf J I z hzJ hJeq hzB

end CritFPTAS.SC.Words
