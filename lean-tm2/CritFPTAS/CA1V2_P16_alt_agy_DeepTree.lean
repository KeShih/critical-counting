import CritFPTAS.CA1V2_P16_alt_agy_PromBridge
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4ShortK
import CritFPTAS.CompT11N_cut_balanced

/-!
# CA-1 v2, P16 (`altAgy`). Deep-Truncation Completeness and `tv` Difference Bridge (`DeepTree`)

For any physical non-`stat` row `i` at truncation depth `r` satisfying `4 * D + 1 ≤ r`:
1. **Dichotomy (`truncCut_eq_or_deep`)**: either `truncCut T r = truncCut T (r + 1)` identically,
   or BOTH `layT (truncCut T r)` and `layT (truncCut T (r + 1))` have `mn ≥ D + 1` (complete
   `d`-ary trees down to depth `D`, with every block root up to depth `D - Lblk - bblk - 1` regular).
2. **Prefix agreement up to depth `D`**: `wordOf`, `layLab`, `zVD`, `sigTD`, `arm`, and `D.J`
   agree identically between `D8.slot x w i r` and `D8.slot x w i (r + 1)` on all positions of
   length `≤ D`, and `D8.terminals` has no pins of length `≤ D` (so `pm_z = pm` on all leaves via
   `IsCut.inj`).
3. **Exact `tv` difference = `rowS` sum (`tv_diff_eq_rowS_sum`, `sum_tv_diff_le_dtSum`)**: on
   `SampleGood`, for any finite set `U` of positions of length `≤ reach` (`reach + 1 ≤ D`),
   `∑ y ∈ U, |tv_r y - tv_{r+1} y| ≤ ∑ wy ∈ (T.S).filter (·.length ≤ reach), |∑ k : Fin 3, rowS ...|`.
4. **Threshold check (`four_mul_deep_le_Ng`)**: `4 * (g + pad + Lblk + bblk + 4) + 1 ≤ Ng L₀.M (firstLevel L₀) g`
   for all `pad ≤ L₀.block.Dc`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi D4 P16 ConcreteD
open SC.Proj SCCutsPre SCLevels CompT11 Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Pure `PTree` completeness below `mn` -/

section PTreeComplete

variable {n : ℕ}

lemma mn_le_child_mn {c : Fin (n + 1) → PTree n} (j : Fin (n + 1)) :
    (node c).mn ≤ (c j).mn + 1 := by
  have h := mn_node_le c j
  omega

lemma sub_some_of_lt_mn : ∀ (T0 : PTree n) (p : Pos n), p.length < T0.mn →
    ∃ s, T0.sub p = some s ∧ T0.mn - p.length ≤ s.mn
  | .leaf, p, hp => by simp [PTree.mn] at hp
  | .node c, [], _ => ⟨.node c, rfl, by simp⟩
  | .node c, j :: p', hp => by
      have hchild : (node c).mn ≤ (c j).mn + 1 := mn_le_child_mn j
      simp only [List.length_cons] at hp ⊢
      obtain ⟨s, hs, hmn⟩ := sub_some_of_lt_mn (c j) p' (by omega)
      exact ⟨s, hs, by omega⟩

lemma mem_nodes_of_lt_mn : ∀ (T0 : PTree n) (p : Pos n), p.length < T0.mn → p ∈ nodes T0
  | .leaf, p, hp => by simp [PTree.mn] at hp
  | .node _, [], _ => Finset.mem_insert_self _ _
  | .node c, j :: p', hp => by
      have hchild : (node c).mn ≤ (c j).mn + 1 := mn_le_child_mn j
      simp only [List.length_cons] at hp
      have hm := mem_nodes_of_lt_mn (c j) p' (by omega)
      simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact Or.inr ⟨j, p', hm, rfl⟩

lemma mn_le_leaf_length : ∀ (T0 : PTree n) (p : Pos n), p ∈ leaves T0 → T0.mn ≤ p.length
  | .leaf, p, hp => by simp [PTree.mn]
  | .node c, p, hp => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
      obtain ⟨j, q, hq, rfl⟩ := hp
      have h1 := mn_le_leaf_length (c j) q hq
      have h2 := mn_le_child_mn (c := c) j
      simp only [List.length_cons]
      omega

lemma isRegOf_false_of_le_mn {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (v : Pos n)
    (hdvd : L ∣ v.length) (hmn : v.length + L + b + 2 ≤ T0.mn) :
    isRegOf L b T0 (fun _ => false) v = true := by
  have hmem : v ∈ SCShort.regRootsT0 L b T0 := by
    rw [altAgyR2.mem_regRootsT0_iff hL T0 v]
    refine ⟨hdvd, fun k hk => ?_⟩
    have hkl : k * L ≤ v.length := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mp hk
    have htake_len : (v.take (k * L)).length = k * L := by
      rw [List.length_take, min_eq_left hkl]
    obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn T0 (v.take (k * L)) (by omega)
    exact ⟨s, hs, by omega⟩
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  rw [decide_eq_true_eq, List.mem_map]
  have hlay : (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
    unfold SCShort.regRootsT0 at hmem
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := hmem
    exact hp
  refine ⟨(v, .regular), List.mem_filter.mpr ⟨hlay, by simp⟩, by simp⟩

lemma promAt_mn_ge : ∀ (T0 : PTree n) (st : Pos n → Bool), T0.mn - 1 ≤ (promAt T0 st).mn
  | .leaf, _ => by simp [PTree.mn, promAt]
  | .node c, st => by
      simp only [promAt]
      split_ifs with hif
      · obtain ⟨i, hi_leaf, _⟩ := hif
        have hchild : (node c).mn ≤ (c i).mn + 1 := mn_le_child_mn i
        cases hci : c i with
        | leaf =>
          rw [hci] at hchild
          simp only [PTree.mn_leaf] at hchild ⊢
          omega
        | node _ => simp [isLeaf, hci] at hi_leaf
      · have hch : ∀ j : Fin (n + 1), (c j).mn - 1 ≤ (promAt (c j) (fun δ => st (j :: δ))).mn :=
          fun j => promAt_mn_ge (c j) (fun δ => st (j :: δ))
        rw [mn_node, mn_node]
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin (n + 1) => (promAt (c j) (fun δ => st (j :: δ))).mn)
        rw [hj₀]
        have hinf : (Finset.univ.inf' Finset.univ_nonempty fun j => (c j).mn) ≤ (c j₀).mn :=
          Finset.inf'_le (f := fun j => (c j).mn) (Finset.mem_univ j₀)
        have := hch j₀
        omega

lemma promAt_sub_some_of_le_mn (T0 : PTree n) (st : Pos n → Bool) (p : Pos n)
    (hp : p.length + 1 < T0.mn) :
    ∃ s, (promAt T0 st).sub p = some s ∧ T0.mn - 1 - p.length ≤ s.mn := by
  have hmn : T0.mn - 1 ≤ (promAt T0 st).mn := promAt_mn_ge T0 st
  obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn (promAt T0 st) p (by omega)
  exact ⟨s, hs, by omega⟩

end PTreeComplete

/-! ## 2. Deep-truncation dichotomy and cut-layout agreement -/

section TruncCutDeep

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

lemma prefix_mem_S_of_isCut {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {pre : Option V} {T : Cut V (n + 1)}
    (hcut : IsCut G (n + 1) u pre T) {γ : Wd (n + 1)} (hγ : γ ∈ T.S) :
    ∀ k : ℕ, γ.take k ∈ T.S := by
  have hlen : ∀ (d0 : ℕ) (w : Wd (n + 1)), w ∈ T.S → w.length = d0 →
      ∀ k ≤ d0, w.take k ∈ T.S := by
    intro d0
    induction d0 with
    | zero =>
      intro w hw h0 k hk
      have : k = 0 := by omega
      subst this; simpa using hcut.root_mem
    | succ d0 ih =>
      intro w hw hlen k hk
      by_cases hk_eq : k = d0 + 1
      · subst hk_eq; rw [← hlen, List.take_length]; exact hw
      · have hne : w ≠ [] := by intro h; simp [h] at hlen
        have hdrop : w.dropLast ∈ T.S := hcut.par_mem w (mem_union_left _ hw) hne
        have hdlen : w.dropLast.length = d0 := by rw [List.length_dropLast, hlen]; omega
        have htk : w.take k = w.dropLast.take k := by
          rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
        rw [htk]
        exact ih w.dropLast hdrop hdlen k (by omega)
  intro k
  by_cases hk : k ≤ γ.length
  · exact hlen γ.length γ hγ rfl k hk
  · rw [List.take_of_length_le (by omega)]; exact hγ

lemma truncCut_eq_of_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {pre : Option V} {T : Cut V (n + 1)}
    (hcut : IsCut G (n + 1) u pre T) {r : ℕ}
    (hlt : ∀ γ ∈ T.S, γ.length < r) :
    truncCut T r = truncCut T (r + 1) := by
  have hP_le : ∀ γ ∈ T.P, γ.length ≤ r := by
    intro γ hγ
    have hne : γ ≠ [] := fun h0 => by
      subst h0; exact Finset.disjoint_left.mp hcut.disj hcut.root_mem hγ
    have hpar := hcut.par_mem γ (mem_union_right _ hγ) hne
    have hpl := hlt γ.dropLast hpar
    rw [List.length_dropLast] at hpl
    have := List.length_pos_iff.mpr hne
    omega
  have hS : (truncCut T r).S = (truncCut T (r + 1)).S := by
    ext γ; simp only [truncCut, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, _⟩; exact ⟨h1, hlt γ h1⟩
  have hP : (truncCut T r).P = (truncCut T (r + 1)).P := by
    ext γ; simp only [truncCut, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, by omega⟩
      · exact absurd h2 (ne_of_lt (hlt γ h1))
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, hP_le γ h1⟩
      · exact absurd h2 (ne_of_lt (Nat.lt_succ_of_lt (hlt γ h1)))
  cases hT : truncCut T r with
  | mk S₁ P₁ lab₁ =>
    cases hT1 : truncCut T (r + 1) with
    | mk S₂ P₂ lab₂ =>
      have hSeq : S₁ = S₂ := by rw [hT, hT1] at hS; exact hS
      have hPeq : P₁ = P₂ := by rw [hT, hT1] at hP; exact hP
      have hLeq : lab₁ = lab₂ := by
        have h1 : (truncCut T r).lab = T.lab := rfl
        have h2 : (truncCut T (r + 1)).lab = T.lab := rfl
        rw [hT] at h1; rw [hT1] at h2; exact h1.trans h2.symm
      subst hSeq; subst hPeq; subst hLeq; rfl

lemma layT_mn_mem_relDepths {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {T : Cut V (n + 1)}
    (hcut : IsCut G (n + 1) u (some v) T) :
    (layT T).mn ∈ relDepths (n + 1) (some v) T [] := by
  let F := T.S.sup List.length + 1
  have hF : ∀ γ ∈ T.S, γ.length < F := fun γ hγ =>
    Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hγ)
  obtain ⟨qb, hqb, hlb⟩ := CompT11.N.exists_leaf_mn_t11 (layT T)
  obtain ⟨γb, hγb, hpreb, hlenb, horb⟩ :=
    CompT11.N.treeOf_leaf_depth_t11 T F hF F [] hcut.root_mem (by simp) qb hqb
  have hmem := CompT11.N.mem_relDepths_t11 (u := v) hγb hpreb horb
  have heq : (layT T).mn = γb.length + 1 - ([] : Wd (n + 1)).length := by
    rw [← hlb, hlenb]
  rwa [heq]

lemma truncCut_mn_ge_of_exists {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {T : Cut V (n + 1)}
    (hcut : IsCut G (n + 1) u (some v) T)
    (hbal : IsBal (n + 1) (some v) 4 T)
    {D r : ℕ} (h4r : 4 * D + 1 ≤ r)
    (hex : ∃ γ₀ ∈ T.S, r ≤ γ₀.length) :
    D + 1 ≤ (layT (truncCut T r)).mn ∧ D + 1 ≤ (layT (truncCut T (r + 1))).mn := by
  obtain ⟨γ₀, hγ₀, hrlen⟩ := hex
  have hr0 : 0 < r := by omega
  have hr1 : 0 < r + 1 := by omega
  have hcut_r : IsCut G (n + 1) u (some v) (truncCut T r) := by
    rw [P15.trunc_stop hcut hr0]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut
  have hcut_r1 : IsCut G (n + 1) u (some v) (truncCut T (r + 1)) := by
    rw [P15.trunc_stop hcut hr1]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut
  have hbal_r : IsBal (n + 1) (some v) 4 (truncCut T r) :=
    P15.Certs.balance_cap (by omega : 1 ≤ n + 1) hcut hbal hr0
  have hbal_r1 : IsBal (n + 1) (some v) 4 (truncCut T (r + 1)) :=
    P15.Certs.balance_cap (by omega : 1 ≤ n + 1) hcut hbal hr1
  -- Depth `r` witness at `truncCut T r`
  have hr_rel : r ∈ relDepths (n + 1) (some v) (truncCut T r) [] := by
    let δ := γ₀.take r
    have hδS : δ ∈ T.S := prefix_mem_S_of_isCut hcut hγ₀ r
    have hδlen : δ.length = r := by simp [δ, min_eq_left hrlen]
    have hδP : δ ∈ (truncCut T r).P := by
      simp only [truncCut, mem_union, mem_filter]
      exact Or.inr ⟨hδS, hδlen⟩
    unfold relDepths
    refine mem_union_left _ (mem_image.mpr ⟨δ, mem_filter.mpr ⟨hδP, List.nil_prefix⟩, ?_⟩)
    simp [hδlen]
  have hmn_r_rel := layT_mn_mem_relDepths hcut_r
  have hle_r := hbal_r [] hcut_r.root_mem r hr_rel _ hmn_r_rel
  -- Depth `≥ r + 1` witness at `truncCut T (r + 1)`
  have hex_r1 : ∃ a ∈ relDepths (n + 1) (some v) (truncCut T (r + 1)) [], r + 1 ≤ a := by
    let δ := γ₀.take r
    have hδS : δ ∈ T.S := prefix_mem_S_of_isCut hcut hγ₀ r
    have hδlen : δ.length = r := by simp [δ, min_eq_left hrlen]
    have hδSr1 : δ ∈ (truncCut T (r + 1)).S := mem_filter.mpr ⟨hδS, by omega⟩
    rcases SCCutsPre.N.cut_bal_aux.exists_leaf_below (by omega : 1 ≤ n + 1) (some v) (truncCut T (r + 1)) hδSr1 with
      ⟨q, hqP, hpre⟩ | ⟨q, hqS, hpre, hmiss⟩
    · have hne : q ≠ δ := fun he =>
        Finset.disjoint_left.mp hcut_r1.disj hδSr1 (he ▸ hqP)
      have hlt : δ.length < q.length :=
        lt_of_le_of_ne hpre.length_le (fun he => hne (List.IsPrefix.eq_of_length hpre he).symm)
      refine ⟨q.length, ?_, by omega⟩
      unfold relDepths
      exact mem_union_left _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqP, List.nil_prefix⟩, by simp⟩)
    · have hle := hpre.length_le
      refine ⟨q.length + 1, ?_, by omega⟩
      unfold relDepths
      exact mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqS, List.nil_prefix, hmiss⟩, by simp⟩)
  obtain ⟨a1, ha1_rel, ha1_ge⟩ := hex_r1
  have hmn_r1_rel := layT_mn_mem_relDepths hcut_r1
  have hle_r1 := hbal_r1 [] hcut_r1.root_mem a1 ha1_rel _ hmn_r1_rel
  exact ⟨by omega, by omega⟩

/-- **Deep-truncation dichotomy**: for `4 * D + 1 ≤ r`, either `truncCut T r = truncCut T (r + 1)`,
or both `layT (truncCut T r)` and `layT (truncCut T (r + 1))` have `mn ≥ D + 1`. -/
theorem truncCut_eq_or_deep {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {T : Cut V (n + 1)}
    (hcut : IsCut G (n + 1) u (some v) T)
    (hbal : IsBal (n + 1) (some v) 4 T)
    {D r : ℕ} (h4r : 4 * D + 1 ≤ r) :
    truncCut T r = truncCut T (r + 1) ∨
      (D + 1 ≤ (layT (truncCut T r)).mn ∧ D + 1 ≤ (layT (truncCut T (r + 1))).mn) := by
  by_cases hex : ∃ γ₀ ∈ T.S, r ≤ γ₀.length
  · exact Or.inr (truncCut_mn_ge_of_exists hcut hbal h4r hex)
  · push Not at hex
    exact Or.inl (truncCut_eq_of_lt hcut hex)

/-! ### Prefix agreement of `truncCut T r` and `T` at depth `≤ r` -/

lemma mem_union_truncCut_iff {T : Cut V (n + 1)} {r : ℕ} {δ : Wd (n + 1)} (hδ : δ.length ≤ r) :
    δ ∈ (truncCut T r).S ∪ (truncCut T r).P ↔ δ ∈ T.S ∪ T.P := by
  simp only [truncCut, mem_union, mem_filter]
  constructor
  · rintro (⟨hS, _⟩ | ⟨hP, _⟩ | ⟨hS, _⟩)
    · exact Or.inl hS
    · exact Or.inr hP
    · exact Or.inl hS
  · rintro (hS | hP)
    · by_cases hlt : δ.length < r
      · exact Or.inl ⟨hS, hlt⟩
      · exact Or.inr (Or.inr ⟨hS, by omega⟩)
    · exact Or.inr (Or.inl ⟨hP, hδ⟩)

lemma usedL_truncCut_eq {T : Cut V (n + 1)} {r : ℕ} {γ : Wd (n + 1)} (hγ : γ.length < r) :
    usedL (truncCut T r) γ = usedL T γ := by
  unfold usedL
  refine List.filter_congr fun i _ => ?_
  have hlen : (γ ++ [i]).length ≤ r := by simp; omega
  simp only [decide_eq_decide]
  exact mem_union_truncCut_iff hlen

lemma slotOf_truncCut_eq {T : Cut V (n + 1)} {r : ℕ} {γ : Wd (n + 1)} (hγ : γ.length < r)
    (j : Fin (n + 1)) :
    slotOf (truncCut T r) γ j = slotOf T γ j := by
  unfold slotOf; rw [usedL_truncCut_eq hγ]

lemma wordOf_truncCut_eq {T : Cut V (n + 1)} {r : ℕ} :
    ∀ (p : Pos n) (γ : Wd (n + 1)), γ.length + p.length ≤ r →
      wordOf (truncCut T r) γ p = wordOf T γ p
  | [], _, _ => rfl
  | j :: p', γ, hlen => by
      simp only [List.length_cons] at hlen
      simp only [wordOf, slotOf_truncCut_eq (by omega : γ.length < r)]
      cases h : slotOf T γ j with
      | none => rfl
      | some i =>
        simp only [Option.bind_some]
        exact wordOf_truncCut_eq p' (γ ++ [i]) (by simp; omega)

lemma layLab_truncCut_eq {T : Cut V (n + 1)} {r : ℕ} {p : Pos n} (hp : p.length ≤ r) :
    layLab (truncCut T r) p = layLab T p := by
  unfold layLab
  rw [wordOf_truncCut_eq p [] (by simpa using hp)]
  rfl

lemma wordOf_length_eq {T : Cut V (n + 1)} :
    ∀ (p : Pos n) (γ w : Wd (n + 1)), wordOf T γ p = some w → w.length = γ.length + p.length
  | [], γ, w, hw => by simp [wordOf] at hw; subst hw; simp
  | j :: p', γ, w, hw => by
      simp only [wordOf] at hw
      cases hs : slotOf T γ j with
      | none => simp [hs] at hw
      | some i =>
        simp only [hs, Option.bind_some] at hw
        have ih := wordOf_length_eq p' (γ ++ [i]) w hw
        simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
        omega

lemma wordOf_prefix {T : Cut V (n + 1)} :
    ∀ (p : Pos n) (γ w : Wd (n + 1)), wordOf T γ p = some w → γ <+: w
  | [], γ, w, hw => by simp [wordOf] at hw; subst hw; exact List.prefix_refl _
  | j :: p', γ, w, hw => by
      simp only [wordOf] at hw
      cases hs : slotOf T γ j with
      | none => simp [hs] at hw
      | some i =>
        simp only [hs, Option.bind_some] at hw
        exact (List.prefix_append γ [i]).trans (wordOf_prefix p' (γ ++ [i]) w hw)

lemma wordOf_inj {T : Cut V (n + 1)} :
    ∀ (p₁ p₂ : Pos n) (γ w : Wd (n + 1)),
      wordOf T γ p₁ = some w → wordOf T γ p₂ = some w → p₁ = p₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: p₂', γ, w, h1, h2 => by
      have l1 := wordOf_length_eq [] γ w h1
      have l2 := wordOf_length_eq (_ :: p₂') γ w h2
      simp only [List.length_nil, List.length_cons] at l1 l2; omega
  | _ :: p₁', [], γ, w, h1, h2 => by
      have l1 := wordOf_length_eq (_ :: p₁') γ w h1
      have l2 := wordOf_length_eq [] γ w h2
      simp only [List.length_nil, List.length_cons] at l1 l2; omega
  | j₁ :: p₁', j₂ :: p₂', γ, w, h1, h2 => by
      simp only [wordOf] at h1 h2
      cases hs1 : slotOf T γ j₁ with
      | none => simp [hs1] at h1
      | some i₁ =>
        cases hs2 : slotOf T γ j₂ with
        | none => simp [hs2] at h2
        | some i₂ =>
          simp only [hs1, hs2, Option.bind_some] at h1 h2
          have hp1 := wordOf_prefix p₁' (γ ++ [i₁]) w h1
          have hp2 := wordOf_prefix p₂' (γ ++ [i₂]) w h2
          obtain ⟨t1, ht1⟩ := hp1
          obtain ⟨t2, ht2⟩ := hp2
          have hcat : γ ++ (i₁ :: t1) = γ ++ (i₂ :: t2) := by
            simpa [List.append_assoc] using ht1.trans ht2.symm
          have hi : i₁ = i₂ := (List.cons.inj (List.append_cancel_left hcat)).1
          subst hi
          have hnd : (usedL T γ).Nodup := (List.nodup_finRange _).filter _
          unfold slotOf at hs1 hs2
          have hlt1 : j₁.val < (usedL T γ).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs1; cases hs1
          have hlt2 : j₂.val < (usedL T γ).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs2; cases hs2
          rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at hs1
          rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at hs2
          have hj : j₁ = j₂ := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hs1.trans hs2.symm))
          subst hj
          exact congrArg (j₁ :: ·) (wordOf_inj p₁' p₂' (γ ++ [i₁]) w h1 h2)

lemma wordOf_some_of_mem_nodes_treeOf (T : Cut V (n + 1)) :
    ∀ (f : ℕ) (γ : Wd (n + 1)) (p : Pos n),
      p ∈ nodes (treeOf T f γ) →
      ∃ w ∈ T.S, wordOf T γ p = some w
  | 0, γ, p, hp => by simp [treeOf, nodes] at hp
  | f + 1, γ, p, hp => by
      by_cases hγ : γ ∈ T.S
      · simp only [treeOf, hγ, ↓reduceIte] at hp
        cases p with
        | nil => exact ⟨γ, hγ, rfl⟩
        | cons j p' =>
          simp only [nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ, true_and,
            mem_image, List.cons.injEq] at hp
          obtain ⟨j', q, hq, he1, he2⟩ := hp
          subst he1; subst he2
          cases hs : slotOf T γ j' with
          | none => simp only [hs, nodes, Finset.notMem_empty] at hq
          | some i =>
            simp only [hs] at hq
            obtain ⟨w, hwS, hww⟩ := wordOf_some_of_mem_nodes_treeOf T f (γ ++ [i]) q hq
            exact ⟨w, hwS, by simp [wordOf, hs, hww]⟩
      · simp [treeOf, hγ, nodes] at hp

lemma wordOf_some_of_mem_nodes (T : Cut V (n + 1)) {p : Pos n} (hp : p ∈ nodes (layT T)) :
    ∃ w ∈ T.S, wordOf T [] p = some w ∧ w.length = p.length ∧ layLab T p = some (T.lab w) := by
  obtain ⟨w, hwS, hww⟩ := wordOf_some_of_mem_nodes_treeOf T (T.S.sup List.length + 1) [] p hp
  have hlen := wordOf_length_eq p [] w hww
  simp only [List.length_nil, zero_add] at hlen
  exact ⟨w, hwS, hww, hlen, by simp [layLab, hww]⟩

lemma wordOf_append {T : Cut V (n + 1)} :
    ∀ (a b : Pos n) (γ : Wd (n + 1)),
      wordOf T γ (a ++ b) = (wordOf T γ a).bind fun w => wordOf T w b
  | [], _, _ => rfl
  | j :: a', b, γ => by
      simp only [List.cons_append, wordOf]
      cases hs : slotOf T γ j with
      | none => rfl
      | some i =>
        simp only [Option.bind_some]
        exact wordOf_append a' b (γ ++ [i])

lemma wordOf_mem_promCut_of_lt_mn {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ z, G.degree z ≤ n + 1 + 1) {u v : V} {T : Cut V (n + 1)}
    (hvu : G.Adj v u) (hcut : IsCut G (n + 1) u (some v) T)
    (pmFn : V → V → Bool) {D : ℕ}
    (hmn : D + 1 ≤ (layT T).mn)
    {p : Pos n} (hp : p.length + 1 ≤ D)
    {wy : Wd (n + 1)} (hww : wordOf T [] p = some wy) :
    wy ∈ (promCut T pmFn).S := by
  have hp_nd : p ∈ nodes (layT T) := mem_nodes_of_lt_mn (layT T) p (by omega)
  obtain ⟨w', hw'S, hw'w, hw'len, _⟩ := wordOf_some_of_mem_nodes T hp_nd
  have heq : wy = w' := Option.some.inj (hww.symm.trans hw'w)
  subst heq
  refine mem_filter.mpr ⟨hw'S, fun q hq hpre => ?_⟩
  obtain ⟨δ, hδf, hδdrop⟩ := mem_image.mp hq
  obtain ⟨hδP, hδne, _⟩ := mem_filter.mp hδf
  have hqlen : q.length ≤ p.length := by rw [← hw'len]; exact hpre.length_le
  have htake_w : ∀ (a b : Pos n) (γ w1 : Wd (n + 1)),
      wordOf T γ (a ++ b) = some w1 → wordOf T γ a = some (w1.take (γ.length + a.length)) := by
    intro a
    induction a with
    | nil =>
      intro b γ w1 hw1
      obtain ⟨t, rfl⟩ := wordOf_prefix b γ w1 hw1
      simp [wordOf, List.take_left']
    | cons j a' ih =>
      intro b γ w1 hw1
      simp only [List.cons_append, wordOf] at hw1 ⊢
      cases hs : slotOf T γ j with
      | none => simp [hs] at hw1
      | some i =>
        simp only [hs, Option.bind_some] at hw1 ⊢
        have := ih b (γ ++ [i]) w1 hw1
        simpa [List.length_append, List.length_singleton, List.length_cons, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using this
  let pq : Pos n := p.take q.length
  have hpq_app : pq ++ p.drop q.length = p := List.take_append_drop q.length p
  have hpq_len : pq.length = q.length := by simp [pq, min_eq_left hqlen]
  have hpq_w : wordOf T [] pq = some q := by
    have h1 := htake_w pq (p.drop q.length) [] wy (hpq_app.symm ▸ hww)
    simp only [List.length_nil, zero_add, hpq_len] at h1
    rw [List.prefix_iff_eq_take.mp hpre]
    exact h1
  let i := δ.getLast hδne
  have hδeq : q ++ [i] = δ := by rw [← hδdrop]; exact List.dropLast_append_getLast hδne
  have hiU : i ∈ usedL T q := by
    unfold usedL
    exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (by rw [hδeq]; exact mem_union_right _ hδP)⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hiU
  have hpq_nd : pq ∈ nodes (layT T) := mem_nodes_of_lt_mn (layT T) pq (by omega)
  have hqS : q ∈ T.S := by
    obtain ⟨w'', hw''S, hw''w, _, _⟩ := wordOf_some_of_mem_nodes T hpq_nd
    exact Option.some.inj (hpq_w.symm.trans hw''w) ▸ hw''S
  have hkids := CompT11.N.kids_le_proof G hdeg hvu hcut hqS
  let j : Fin (n + 1) := ⟨idx, by omega⟩
  have hsj : slotOf T q j = some i := by
    unfold slotOf; rw [List.getElem?_eq_getElem hidx, hget]
  have hchild_w : wordOf T [] (pq ++ [j]) = some δ := by
    rw [wordOf_append, hpq_w, Option.bind_some, wordOf, hsj, Option.bind_some, wordOf, hδeq]
  have hchild_nd : pq ++ [j] ∈ nodes (layT T) :=
    mem_nodes_of_lt_mn (layT T) (pq ++ [j]) (by simp [hpq_len]; omega)
  obtain ⟨w'', hw''S, hw''w, _, _⟩ := wordOf_some_of_mem_nodes T hchild_nd
  have hδS : δ ∈ T.S := Option.some.inj (hchild_w.symm.trans hw''w) ▸ hw''S
  exact Finset.disjoint_left.mp hcut.disj hδS hδP

end TruncCutDeep

/-! ## 3. Slot agreement, leaf-status invariance, and exact `tv` difference bridge -/

section SlotDeepBridge

variable {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc (n + 1))

local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

lemma slot_c_eq (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (r : ℕ) :
    (D8.slot x w i r).c = truncCut (D6.cut x w i (some a)) r := by
  change D8.cutC x.P (truncCut (D6.cut x w i (D6.physical x w i)) r) = _
  rw [hphys]; simp [D8.cutC]

lemma slot_u_eq (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (r : ℕ) :
    (D8.slot x w i r).u = D6.vertex x w a.1 := by
  change D6.vertex x w (((D6.physical x w i).map Prod.fst).getD i.st) = _
  rw [hphys]; rfl

lemma slot_eq_of_truncCut_eq (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t)
    (a : D6.Label (n + 1)) (hphys : D6.physical x w i = some a) {r : ℕ}
    (heq : truncCut (D6.cut x w i (some a)) r = truncCut (D6.cut x w i (some a)) (r + 1)) :
    D8.slot x w i r = D8.slot x w i (r + 1) := by
  unfold D8.slot
  rw [hphys]
  dsimp only
  rw [heq]

lemma slot_layLab_agree (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) {r : ℕ} {q : Pos n} (hq : q.length ≤ r) :
    layLab (D8.slot x w i r).c q = layLab (D8.slot x w i (r + 1)).c q := by
  rw [slot_c_eq x w i a hphys r, slot_c_eq x w i a hphys (r + 1),
    layLab_truncCut_eq hq, layLab_truncCut_eq (by omega)]

lemma slot_zVD_agree (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) {r : ℕ} {q : Pos n} (hq : q.length ≤ r) :
    D8.zVD (D8.slot x w i r) q = D8.zVD (D8.slot x w i (r + 1)) q := by
  unfold D8.zVD
  rw [slot_layLab_agree x w i a hphys hq, slot_u_eq x w i a hphys r, slot_u_eq x w i a hphys (r + 1)]

lemma slot_sigTD_agree (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (σ : Finset x.V) {r : ℕ} {q : Pos n} (hq : q.length ≤ r) :
    D8.sigTD (D8.slot x w i r) σ q = D8.sigTD (D8.slot x w i (r + 1)) σ q := by
  unfold D8.sigTD SC.Proj.pullS
  rw [slot_layLab_agree x w i a hphys hq]

lemma slot_arm_agree (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) {r : ℕ} {q : Pos n} (hq : q.length ≤ r) :
    D8.arm x (D8.slot x w i r) q = D8.arm x (D8.slot x w i (r + 1)) q := by
  unfold D8.arm SCShort.armOf
  rw [slot_u_eq x w i a hphys r, slot_u_eq x w i a hphys (r + 1)]
  have hmap : (List.range (q.length + 1)).map (fun k => layLab (D8.slot x w i r).c (q.take k)) =
      (List.range (q.length + 1)).map (fun k => layLab (D8.slot x w i (r + 1)).c (q.take k)) :=
    List.map_congr_left fun k _ => slot_layLab_agree x w i a hphys
      (by rw [List.length_take]; exact (Nat.min_le_right k q.length).trans hq)
  dsimp only
  rw [hmap]

lemma slot_chain_agree (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) {r : ℕ} :
    ∀ k : ℕ, k ≤ r →
      D8.chain (d := n + 1) (D8.slot x w i r).c (D6.vertex x w) a.1 k =
        D8.chain (d := n + 1) (D8.slot x w i (r + 1)).c (D6.vertex x w) a.1 k := by
  have hlen : ∀ (c : Cut x.V (n + 1 - 1 + 1)) (v : ℕ → x.V) (j k : ℕ),
      (D8.chain (d := n + 1) c v j k).length = k := by
    intro c v j k
    induction k with
    | zero => rfl
    | succ k ih => simp [D8.chain, ih]
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    simp only [D8.chain, ihk]
    congr 2
    unfold D8.nextIdx
    congr 1
    congr 1
    funext j
    have hqlen : (D8.chain (d := n + 1) (D8.slot x w i (r + 1)).c (D6.vertex x w) a.1 k ++ [j]).length ≤ r := by
      simp [hlen]; omega
    rw [slot_layLab_agree x w i a hphys hqlen]

lemma slot_J_agree (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) {r k : ℕ} (hk : k + 1 ≤ r) :
    (D8.slot x w i r).J k = (D8.slot x w i (r + 1)).J k := by
  have hlen : ∀ (c : Cut x.V (n + 1 - 1 + 1)) (v : ℕ → x.V) (j k : ℕ),
      (D8.chain (d := n + 1) c v j k).length = k := by
    intro c v j k
    induction k with
    | zero => rfl
    | succ k ih => simp [D8.chain, ih]
  change D8.nextIdx (d := n + 1) (D8.slot x w i r).c (D6.vertex x w ((((D6.physical x w i).map Prod.fst).getD i.st) + 2 + k))
      (D8.chain (d := n + 1) (D8.slot x w i r).c (D6.vertex x w) (((D6.physical x w i).map Prod.fst).getD i.st) k) =
    D8.nextIdx (d := n + 1) (D8.slot x w i (r + 1)).c (D6.vertex x w ((((D6.physical x w i).map Prod.fst).getD i.st) + 2 + k))
      (D8.chain (d := n + 1) (D8.slot x w i (r + 1)).c (D6.vertex x w) (((D6.physical x w i).map Prod.fst).getD i.st) k)
  rw [hphys]
  change D8.nextIdx (d := n + 1) (D8.slot x w i r).c (D6.vertex x w (a.1 + 2 + k))
      (D8.chain (d := n + 1) (D8.slot x w i r).c (D6.vertex x w) a.1 k) =
    D8.nextIdx (d := n + 1) (D8.slot x w i (r + 1)).c (D6.vertex x w (a.1 + 2 + k))
      (D8.chain (d := n + 1) (D8.slot x w i (r + 1)).c (D6.vertex x w) a.1 k)
  rw [slot_chain_agree x w i a hphys k (by omega)]
  unfold D8.nextIdx
  congr 1
  congr 1
  funext j
  have hqlen : (D8.chain (d := n + 1) (D8.slot x w i (r + 1)).c (D6.vertex x w) a.1 k ++ [j]).length ≤ r := by
    simp [hlen]; omega
  rw [slot_layLab_agree x w i a hphys hqlen]

lemma slot_chainPath_agree (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) {r l : ℕ} (hl : l ≤ r) :
    SC.Phi.K4.chainPath (D8.slot x w i r).J l = SC.Phi.K4.chainPath (D8.slot x w i (r + 1)).J l := by
  unfold SC.Phi.K4.chainPath
  refine List.map_congr_left fun k hk => ?_
  exact slot_J_agree x w i a hphys (by have := List.mem_range.mp hk; omega)

/-- On a deep slot tree (`D + 1 ≤ (T0D D).mn`), `D8.marks` with `pm_z` agrees with `D8.marks`
with `pm` everywhere when `z.length + 1 ≤ D`, because `IsCut.inj` forces `zVD D γ.dropLast ≠ zVD D z`
for every real leaf `γ` of `T0D D`. -/
lemma marks_pmz_eq_pm_of_deep (ht : 1 ≤ x.t) (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    {D r : ℕ} (hr : 1 ≤ r) (hmn : D + 1 ≤ (D8.T0D (D8.slot x w i r)).mn)
    {z : Pos n} (hz : z.length + 1 ≤ D) (pm : D8.Dart x → Bool) :
    let D_r := D8.slot x w i r
    let pins := D8.terminals x K₀ D_r none
    D8.marks x D_r (pins ∪ pins) (fun e => if e.2 = D8.zVD D_r z then false else pm e) =
      D8.marks x D_r pins pm := by
  dsimp only
  let D_r := D8.slot x w i r
  let T := D6.cut x w i (some a)
  obtain ⟨u, _, _, _, hcut, _, _, _⟩ := physical_cut_adm hd x ht w hw i a hphys hwgt
  have hDc : D_r.c = truncCut T r := slot_c_eq x w i a hphys r
  have hcut_r : IsCut x.P.GS (n + 1) u (some (D6.vertex x w a.1)) (truncCut T r) := by
    rw [P15.trunc_stop hcut (by omega : 0 < r)]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut
  funext γ
  simp only [D8.marks, Finset.union_idempotent]
  by_cases hγ : γ ∈ D8.terminals x K₀ D_r none
  · have hγ_t : decide (γ ∈ D8.terminals x K₀ D_r none) = true := decide_eq_true hγ
    rw [hγ_t, Bool.true_and, Bool.true_and]
    have hleaf : γ ∈ leaves (D8.T0D D_r) := (mem_filter.mp hγ).1
    have hsome : (layLab D_r.c γ).isSome := (mem_filter.mp hγ).2
    have hγlen : D + 1 ≤ γ.length := hmn.trans (mn_le_leaf_length (D8.T0D D_r) γ hleaf)
    have hγne : γ ≠ [] := fun h0 => by simp [h0] at hγlen
    have hz_nd : z ∈ nodes (layT (truncCut T r)) := by
      have : layT (truncCut T r) = D8.T0D D_r := by unfold D8.T0D; rw [hDc]
      rw [this]; exact mem_nodes_of_lt_mn (D8.T0D D_r) z (by dsimp only [D_r]; omega)
    obtain ⟨wz, hwzS, hwzw, hwzlen, hwzlab⟩ := wordOf_some_of_mem_nodes (truncCut T r) hz_nd
    obtain ⟨vγ, hvγ⟩ := Option.isSome_iff_exists.mp hsome
    rw [hDc] at hvγ
    obtain ⟨wγ, hwγw, _⟩ := Option.map_eq_some_iff.mp hvγ
    have hγ_drop : wordOf (truncCut T r) [] γ.dropLast = some wγ.dropLast := by
      have hlen_wγ := wordOf_length_eq γ [] wγ hwγw
      simp only [List.length_nil, zero_add] at hlen_wγ
      have hdrop_app : γ.dropLast ++ [γ.getLast hγne] = γ := List.dropLast_append_getLast hγne
      rw [← hdrop_app, wordOf_append] at hwγw
      cases hdl : wordOf (truncCut T r) [] γ.dropLast with
      | none => simp [hdl] at hwγw
      | some wdl =>
        rw [hdl, Option.bind_some] at hwγw
        simp only [wordOf] at hwγw
        cases hs : slotOf (truncCut T r) wdl (γ.getLast hγne) with
        | none => simp [hs] at hwγw
        | some idx =>
          simp only [hs, Option.bind_some, Option.some.injEq] at hwγw
          rw [← hwγw, List.dropLast_concat]
    have hdl_mem : wγ.dropLast ∈ (truncCut T r).S := by
      have hdl_app : γ.dropLast ++ [γ.getLast hγne] = γ := List.dropLast_append_getLast hγne
      have hwγ_len := wordOf_length_eq γ [] wγ hwγw
      simp only [List.length_nil, zero_add] at hwγ_len
      have hdl_w_len := wordOf_length_eq γ.dropLast [] wγ.dropLast hγ_drop
      simp only [List.length_nil, zero_add] at hdl_w_len
      -- Show `wγ ∈ (truncCut T r).S ∪ (truncCut T r).P` from `wordOf = some wγ`
      have hwγ_in : wγ ∈ (truncCut T r).S ∪ (truncCut T r).P := by
        rw [← hdl_app, wordOf_append, hγ_drop, Option.bind_some, wordOf] at hwγw
        cases hs : slotOf (truncCut T r) wγ.dropLast (γ.getLast hγne) with
        | none => simp [hs] at hwγw
        | some idx =>
          simp only [hs, Option.bind_some, wordOf, Option.some.injEq] at hwγw
          rw [← hwγw]
          unfold slotOf usedL at hs
          exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? hs)).2
      have hwγ_ne : wγ ≠ [] := by intro h0; simp [h0] at hwγ_len; omega
      exact hcut_r.par_mem wγ hwγ_in hwγ_ne
    have hne_w : wγ.dropLast ≠ wz := by
      intro heq
      have h1 := wordOf_length_eq γ.dropLast [] wγ.dropLast hγ_drop
      simp only [List.length_nil, zero_add] at h1
      rw [heq, hwzlen, List.length_dropLast] at h1
      omega
    have hne_v : (truncCut T r).lab wγ.dropLast ≠ (truncCut T r).lab wz := fun heq =>
      hne_w (hcut_r.inj hdl_mem hwzS heq)
    have he2 : (D8.occEdgeD D_r γ).2 ≠ D8.zVD D_r z := by
      simp only [D8.occEdgeD, hγne, ↓reduceIte, D8.zVD, hDc]
      rw [hwzlab, show layLab (truncCut T r) γ.dropLast = some ((truncCut T r).lab wγ.dropLast) by
        simp [layLab, hγ_drop]]
      exact hne_v
    rw [if_neg he2]
  · have hγ_f : decide (γ ∈ D8.terminals x K₀ D_r none) = false := decide_eq_false hγ
    rw [hγ_f, Bool.false_and, Bool.false_and]

/-- **Exact `tv` difference = `rowS` sum** on `SampleGood` for `D + 1 ≤ mn(T0D D_r), mn(T0D D_{r+1})`
and `y.length + 1 ≤ D`. -/
theorem tv_diff_eq_rowS_sum (ht : 1 ≤ x.t) (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample L₀ p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    {D r : ℕ} (hr : 1 ≤ r) (hDr : D + 1 ≤ r)
    (hmn_r : D + 1 ≤ (D8.T0D (D8.slot x w i r)).mn)
    (hmn_r1 : D + 1 ≤ (D8.T0D (D8.slot x w i (r + 1))).mn)
    {y : Pos n} (hy : y.length + 1 ≤ D) :
    let draw := D6.observed x L₀ p η
    let D_r := D8.slot x w i r
    let D_r1 := D8.slot x w i (r + 1)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
    let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ∃ wy ∈ T.S,
      wordOf T [] y = some wy ∧
      wy.length = y.length ∧
      tv (promAt (D8.T0D D_r) st_r) (D8.sigTD D_r draw.spin) y -
        tv (promAt (D8.T0D D_r1) st_r1) (D8.sigTD D_r1 draw.spin) y =
        ∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
          (ConcreteD.bv draw.redraw) := by
  dsimp only
  let draw := D6.observed x L₀ p η
  let D_r := D8.slot x w i r
  let D_r1 := D8.slot x w i (r + 1)
  let pmFn := D6.promote x w draw.status (some a)
  let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
  let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
  let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
  let T := D6.cut x w i (some a)
  let rp := D6.actual x w L₀ draw.status
  obtain ⟨u, _, _, hadj, hcut, _, _, _⟩ := physical_cut_adm hd x ht w hw i a hphys hwgt
  have hDc_r : D_r.c = truncCut T r := slot_c_eq x w i a hphys r
  have hDc_r1 : D_r1.c = truncCut T (r + 1) := slot_c_eq x w i a hphys (r + 1)
  have hmn_lay_r : D + 1 ≤ (layT (truncCut T r)).mn := by
    have : layT (truncCut T r) = D8.T0D D_r := by unfold D8.T0D; rw [hDc_r]
    rw [this]; exact hmn_r
  have hmn_lay_r1 : D + 1 ≤ (layT (truncCut T (r + 1))).mn := by
    have : layT (truncCut T (r + 1)) = D8.T0D D_r1 := by unfold D8.T0D; rw [hDc_r1]
    rw [this]; exact hmn_r1
  have hy_nd_r : y ∈ nodes (layT (truncCut T r)) := mem_nodes_of_lt_mn _ y (by omega)
  obtain ⟨wy, hwy_rS, hwy_rw, hwy_len, _⟩ := wordOf_some_of_mem_nodes (truncCut T r) hy_nd_r
  have hwy_T : wy ∈ T.S := (mem_filter.mp hwy_rS).1
  have hwy_wT : wordOf T [] y = some wy := by
    rw [← wordOf_truncCut_eq (r := r) y [] (by simp; omega)]; exact hwy_rw
  have hwy_r1w : wordOf (truncCut T (r + 1)) [] y = some wy := by
    rw [wordOf_truncCut_eq (r := r + 1) y [] (by simp; omega)]; exact hwy_wT
  have hcut_r : IsCut x.P.GS (n + 1) u (some (D6.vertex x w a.1)) (truncCut T r) := by
    rw [P15.trunc_stop hcut (by omega : 0 < r)]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut
  have hcut_r1 : IsCut x.P.GS (n + 1) u (some (D6.vertex x w a.1)) (truncCut T (r + 1)) := by
    rw [P15.trunc_stop hcut (by omega : 0 < r + 1)]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut
  have hwy_pr : wy ∈ (promCut (truncCut T r) pmFn).S :=
    wordOf_mem_promCut_of_lt_mn x.P.GS_degree_le hadj hcut_r pmFn hmn_lay_r hy hwy_rw
  have hwy_pr1 : wy ∈ (promCut (truncCut T (r + 1)) pmFn).S :=
    wordOf_mem_promCut_of_lt_mn x.P.GS_degree_le hadj hcut_r1 pmFn hmn_lay_r1 hy hwy_r1w
  have hfc_r := tv_promAt_eq_fcCut hd Q ε h p x ht w hw hgood i a hphys hwgt hr hwy_pr hwy_rw
  have hfc_r1 := tv_promAt_eq_fcCut hd Q ε h p x ht w hw hgood i a hphys hwgt (by omega : 1 ≤ r + 1) hwy_pr1 hwy_r1w
  dsimp only at hfc_r hfc_r1
  refine ⟨wy, hwy_T, hwy_wT, hwy_len, ?_⟩
  rw [hfc_r, hfc_r1]
  -- Match `∑ k : Fin 3, SCLevels.rowS` via `SCLevels.chg3_sum`
  have hFT : rp.F.T i = T := by
    change D6.cut x w i (D6.physical x w i) = T; rw [hphys]
  have hFpm : rp.F.pm i = pmFn := by
    change D6.promote x w draw.status (D6.physical x w i) = pmFn; rw [hphys]
  have hFpos : rp.F.pos i = a.1 := by
    change ((D6.physical x w i).map Prod.fst).getD i.st = a.1; rw [hphys]; rfl
  have hbb : bbOf x.P w a.1 = D6.vertex x w a.1 := (congrFun (D6.vertex_eq x w hw) a.1).symm
  have hapre : ({ rp.F with y := fun _ => wy }.apre (bbOf x.P w) i) =
      if wy = [] then D6.vertex x w a.1 else T.lab wy.dropLast := by
    unfold LvRows.apre
    dsimp only
    rw [hFpos, hFT, hbb]
  unfold SCLevels.rowS
  dsimp only [LvRows.T, LvRows.y, LvRows.pm]
  rw [hapre, hFT, hFpm, SCLevels.chg3_sum]

/-- **Summed `tv` difference bound over any finite set `U` of positions of length `≤ reach`**:
`∑ y ∈ U, |tv_r y - tv_{r+1} y| ≤ ∑ wy ∈ (T.S).filter (·.length ≤ reach), |∑ k : Fin 3, rowS ...|`. -/
theorem sum_tv_diff_le_dtSum (ht : 1 ≤ x.t) (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample L₀ p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    {reach D r : ℕ} (hr : 1 ≤ r) (hDr : D + 1 ≤ r) (hreach : reach + 1 ≤ D)
    (hmn_r : D + 1 ≤ (D8.T0D (D8.slot x w i r)).mn)
    (hmn_r1 : D + 1 ≤ (D8.T0D (D8.slot x w i (r + 1))).mn)
    (U : Finset (Pos n)) (hU : ∀ y ∈ U, y.length ≤ reach) :
    let draw := D6.observed x L₀ p η
    let D_r := D8.slot x w i r
    let D_r1 := D8.slot x w i (r + 1)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
    let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ∑ y ∈ U, |tv (promAt (D8.T0D D_r) st_r) (D8.sigTD D_r draw.spin) y -
        tv (promAt (D8.T0D D_r1) st_r1) (D8.sigTD D_r1 draw.spin) y| ≤
      ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ reach),
        |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
          (ConcreteD.bv draw.redraw)| := by
  classical
  dsimp only
  let draw := D6.observed x L₀ p η
  let D_r := D8.slot x w i r
  let D_r1 := D8.slot x w i (r + 1)
  let pmFn := D6.promote x w draw.status (some a)
  let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
  let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
  let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
  let T := D6.cut x w i (some a)
  let rp := D6.actual x w L₀ draw.status
  let φ : Pos n → Wd (n + 1) := fun y => (wordOf T [] y).getD []
  have hspec : ∀ y ∈ U,
      φ y ∈ T.S.filter (fun wy => wy.length ≤ reach) ∧
      wordOf T [] y = some (φ y) ∧
      |tv (promAt (D8.T0D D_r) st_r) (D8.sigTD D_r draw.spin) y -
        tv (promAt (D8.T0D D_r1) st_r1) (D8.sigTD D_r1 draw.spin) y| =
      |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => φ y } r (i, k)
        (ConcreteD.bv draw.redraw)| := by
    intro y hyU
    have hylen := hU y hyU
    obtain ⟨wy, hwyS, hwyw, hwylen, hdiff⟩ := tv_diff_eq_rowS_sum hd Q ε h p x ht w hw hgood
      i a hphys hwgt hr hDr hmn_r hmn_r1 (by omega : y.length + 1 ≤ D)
    have hφ : φ y = wy := by
      change (wordOf (D6.cut x w i (some a)) [] y).getD [] = wy
      rw [hwyw]; rfl
    refine ⟨mem_filter.mpr ⟨hφ ▸ hwyS, by rw [hφ, hwylen]; exact hylen⟩, hφ ▸ hwyw, ?_⟩
    rw [hφ, hdiff]
  have hinj : Set.InjOn φ (U : Set (Pos n)) := fun y₁ hy₁ y₂ hy₂ heq =>
    wordOf_inj y₁ y₂ [] (φ y₁) (hspec y₁ hy₁).2.1 (heq ▸ (hspec y₂ hy₂).2.1)
  have hsub : U.image φ ⊆ T.S.filter (fun wy => wy.length ≤ reach) := fun wy hwy => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hwy
    exact (hspec y hy).1
  let G : Wd (n + 1) → ℝ := fun wy =>
    |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
      (ConcreteD.bv draw.redraw)|
  calc ∑ y ∈ U, |tv (promAt (D8.T0D D_r) st_r) (D8.sigTD D_r draw.spin) y -
          tv (promAt (D8.T0D D_r1) st_r1) (D8.sigTD D_r1 draw.spin) y|
      = ∑ y ∈ U, G (φ y) := sum_congr rfl fun y hy => (hspec y hy).2.2
    _ = ∑ wy ∈ U.image φ, G wy := (Finset.sum_image (f := G) fun _ hy₁ _ hy₂ he => hinj hy₁ hy₂ he).symm
    _ ≤ ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ reach), G wy :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

end SlotDeepBridge

/-! ## 4. Threshold inequality `4 * (g + pad + Lblk + bblk + 4) + 1 ≤ Ng L₀.M (firstLevel L₀) g` -/

section DeepThreshold

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

lemma four_mul_deep_le_Ng {g pad : ℕ} (hpad : pad ≤ (plan hd Q ε h).block.Dc) :
    let L₀ := plan hd Q ε h
    4 * (g + pad + L₀.block.Lblk + L₀.block.bblk + 4) + 1 ≤
      SCStops.Ng L₀.M (D4.firstLevel L₀) g := by
  dsimp only
  let L₀ := plan hd Q ε h
  have hM : 4 ≤ L₀.M := by
    change 4 ≤ D0.stopSlope hd
    exact D0.stopSlope_ge hd
  have hfirst : L₀.site + L₀.block.Bbuf + 4 ≤ D4.firstLevel L₀ := by
    unfold D4.firstLevel; omega
  -- `L₀.block.Bbuf = Blast + Dc = 2 * Blast + 1`, `Blast = 4 * (Lblk + bblk + 1)`
  have hBlast : L₀.block.Blast = 4 * (L₀.block.Lblk + L₀.block.bblk + 1) := rfl
  have hDc : L₀.block.Dc = L₀.block.Blast + 1 := rfl
  have hBbuf : L₀.block.Bbuf = L₀.block.Blast + L₀.block.Dc := rfl
  have hgap : 4 * L₀.block.Bbuf + 5 ≤ L₀.block.g := le_max_right 6 _
  have hsite : 2 * L₀.block.g ≤ L₀.site := by
    change 2 * D0.gap d (D0.small hd ε) ≤ D0.sitePrice d (D0.small hd ε)
    unfold D0.sitePrice
    have h1 : 2 * D0.gap d (D0.small hd ε) ≤
        D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4 := by omega
    have h2 : 1 ≤ D0.gap d (D0.small hd ε) + 1 := Nat.succ_pos _
    have h3 : 1 ≤ D0.roles d + 1 := Nat.succ_pos _
    calc 2 * D0.gap d (D0.small hd ε)
        ≤ (D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4) * 1 * 1 := by omega
      _ ≤ (D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4) *
            (D0.gap d (D0.small hd ε) + 1) * (D0.roles d + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
  unfold SCStops.Ng
  have hMg : 4 * (1 + g) ≤ L₀.M * (1 + g) := Nat.mul_le_mul_right (1 + g) hM
  dsimp only [L₀] at hM hfirst hBlast hDc hBbuf hgap hsite hMg ⊢
  omega

end DeepThreshold

end CritFPTAS.CA1V2J.P16.altAgy
end
