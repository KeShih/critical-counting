import CritFPTAS.CA1V2_P25_alt_agy_RowsBase
import CritFPTAS.CompT11
import CritFPTAS.CompT11N_cut_balanced
import CritFPTAS.SCCutsPreN_cut_bal
import CritFPTAS.SCCutsPivotN_cut_piv
import CritFPTAS.SCLevelsN_win
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P25 (`altAgy`). Slot balance, arm injectivity, and non-`.z4` row bounds

Proves completely explicit (zero `Classical.choose`) bounds for:
1. `Balanced 4 (D8.T0D (D8.slot x w i n))` and `arm_injective` on every `D8.slot`;
2. Real-valued projection coefficients `blkA`, `blkC`, `lastC`, `k3Q`, `k3C`,
   `z4KOrig`, `z4UOrig` for arbitrary unrestricted spins `σ` (no `TFeas`);
3. `D8.before` bounds for all non-`.z4` rows (`.fore`, `.stop`, `.phys`, `.aux`
   unconditional; `.mat` linear in `max bumpDerivMax 144`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsBefore

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree SCAn.Poisson
open CritFPTAS.CA1V2J.P25.altAgy.RowsBase

open private isCut_trunc from CritFPTAS.SCLevelsN_win
open private nonreg_mx_k6 mem_layoutT0_props_k6 isRegOf_spec_k6 from CritFPTAS.SCProjN_k6_first

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! ## 1. Slot tree balance (`Balanced 4`) and arm injectivity -/

section SlotBalance

private lemma cap_mn_eq {n : ℕ} : ∀ (r : ℕ) (t : PTree n), (cap r t).mn = min r t.mn
  | 0, t => by simp [cap_zero]
  | r + 1, .leaf => by simp [cap_leaf]
  | r + 1, .node c => by
      rw [cap_node, mn_node, mn_node]
      have h : (Finset.univ.inf' Finset.univ_nonempty fun i => (cap r (c i)).mn) =
          min r (Finset.univ.inf' Finset.univ_nonempty fun i => (c i).mn) := by
        apply le_antisymm
        · refine le_min ?_ ?_
          · obtain ⟨i, _⟩ := exists_mn_node c
            exact (Finset.inf'_le _ (mem_univ i)).trans (by rw [cap_mn_eq]; exact min_le_left _ _)
          · refine Finset.le_inf' _ _ fun i _ =>
              (Finset.inf'_le _ (mem_univ i)).trans (by rw [cap_mn_eq]; exact min_le_right _ _)
        · refine Finset.le_inf' _ _ fun i _ => ?_
          rw [cap_mn_eq]
          exact le_min (min_le_left _ _) ((min_le_right _ _).trans (Finset.inf'_le _ (mem_univ i)))
      rw [h]; omega

private lemma cap_mx_eq {n : ℕ} : ∀ (r : ℕ) (t : PTree n), (cap r t).mx = min r t.mx
  | 0, t => by simp [cap_zero]
  | r + 1, .leaf => by simp [cap_leaf]
  | r + 1, .node c => by
      rw [cap_node, mx_node, mx_node]
      have h : (Finset.univ.sup fun i => (cap r (c i)).mx) =
          min r (Finset.univ.sup fun i => (c i).mx) := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ => ?_
          rw [cap_mx_eq]
          exact le_min (min_le_left _ _)
            ((min_le_right _ _).trans (Finset.le_sup (f := fun k => (c k).mx) (mem_univ i)))
        · obtain ⟨i, hi⟩ := mx_node_eq_child c
          have hle : min r (c i).mx ≤ Finset.univ.sup fun k => (cap r (c k)).mx := by
            rw [← cap_mx_eq]; exact Finset.le_sup (f := fun k => (cap r (c k)).mx) (mem_univ i)
          have hsup : (Finset.univ.sup fun k => (c k).mx) = (c i).mx := by
            have := mx_node c; omega
          rwa [hsup]
      rw [h]; omega

private lemma balanced_cap {n K : ℕ} (hK : 1 ≤ K) :
    ∀ (r : ℕ) {t : PTree n}, Balanced K t → Balanced K (cap r t)
  | 0, t, _ => by rw [cap_zero]; trivial
  | r + 1, .leaf, _ => by rw [cap_leaf]; trivial
  | r + 1, .node c, hb => by
      rw [cap_node]
      refine ⟨?_, fun i => balanced_cap hK r (hb.2 i)⟩
      have hmx := cap_mx_eq (r + 1) (.node c)
      have hmn := cap_mn_eq (r + 1) (.node c)
      rw [cap_node] at hmx hmn
      have hb0 := hb.1
      rw [hmx, hmn]
      rcases le_total (r + 1) (PTree.node c).mn with hle | hle
      · rw [min_eq_left hle]
        exact (min_le_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
      · rw [min_eq_right hle]
        exact (min_le_right _ _).trans hb0

private lemma layT_truncCut_eq_cap {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (T : SCCutsPre.Cut V (n + 1)) (r : ℕ) :
    CompT11.layT (SCLevels.truncCut T r) = cap r (CompT11.layT T) := by
  have htree : ∀ (f g : ℕ) (γ : List (Fin (n + 1 + 1))),
      (∀ δ ∈ (SCLevels.truncCut T r).S, δ.length < f + γ.length) →
      (∀ δ ∈ T.S, δ.length < g + γ.length) →
      γ.length ≤ r →
      CompT11.treeOf (SCLevels.truncCut T r) f γ = cap (r - γ.length) (CompT11.treeOf T g γ) := by
    intro f
    induction f with
    | zero =>
      intro g γ hf _ hle
      have hnot : γ ∉ (SCLevels.truncCut T r).S := fun hm => by have := hf γ hm; omega
      have hcases : γ.length = r ∨ γ ∉ T.S := by
        simp only [SCLevels.truncCut, mem_filter, not_and, not_lt] at hnot
        by_cases hS : γ ∈ T.S
        · left; have := hnot hS; omega
        · exact Or.inr hS
      rcases hcases with hEq | hnotS
      · rw [CompT11.treeOf, hEq, Nat.sub_self, cap_zero]
      · rw [CompT11.treeOf, CompT11.treeOf_not_mem_t11 T hnotS, cap_leaf]
    | succ f ih =>
      intro g γ hf hg hle
      by_cases hγS : γ ∈ (SCLevels.truncCut T r).S
      · have hγT : γ ∈ T.S := (mem_filter.mp hγS).1
        have hlt : γ.length < r := (mem_filter.mp hγS).2
        have hgpos : ∃ g', g = g' + 1 := by
          have := hg γ hγT; exact Nat.exists_eq_succ_of_ne_zero (by omega)
        obtain ⟨g', rfl⟩ := hgpos
        rw [CompT11.treeOf, if_pos hγS, CompT11.treeOf, if_pos hγT]
        have hsub : r - γ.length = (r - (γ.length + 1)) + 1 := by omega
        rw [hsub, cap_node]
        congr 1; funext j
        have hused : CompT11.usedL (SCLevels.truncCut T r) γ = CompT11.usedL T γ := by
          unfold CompT11.usedL
          congr 1; funext i
          simp only [SCLevels.truncCut, mem_union, mem_filter, List.length_append, List.length_singleton]
          refine decide_eq_decide.mpr ⟨?_, ?_⟩
          · rintro (⟨h1, _⟩ | (⟨h1, _⟩ | ⟨h1, _⟩))
            · exact Or.inl h1
            · exact Or.inr h1
            · exact Or.inl h1
          · rintro (h1 | h1)
            · by_cases heq : γ.length + 1 = r
              · exact Or.inr (Or.inr ⟨h1, heq⟩)
              · exact Or.inl ⟨h1, by omega⟩
            · exact Or.inr (Or.inl ⟨h1, by omega⟩)
        have hslot : CompT11.slotOf (SCLevels.truncCut T r) γ j = CompT11.slotOf T γ j := by
          unfold CompT11.slotOf; rw [hused]
        rw [hslot]
        cases CompT11.slotOf T γ j with
        | none => simp [cap_leaf]
        | some i =>
          have h1 := ih g' (γ ++ [i])
            (fun δ hδ => by have := hf δ hδ; simp at this ⊢; omega)
            (fun δ hδ => by have := hg δ hδ; simp at this ⊢; omega)
            (by simp; omega)
          simpa [List.length_append] using h1
      · rw [CompT11.treeOf, if_neg hγS]
        simp only [SCLevels.truncCut, mem_filter, not_and, not_lt] at hγS
        by_cases hγT : γ ∈ T.S
        · have heq : γ.length = r := by have := hγS hγT; omega
          rw [heq, Nat.sub_self, cap_zero]
        · rw [CompT11.treeOf_not_mem_t11 T hγT, cap_leaf]
  simpa [CompT11.layT] using htree _ _ []
    (fun δ hδ => Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hδ))
    (fun δ hδ => Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hδ))
    (Nat.zero_le r)

private lemma isBal_fwdPart {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {a u : V} {T : SCCutsPre.Cut V d}
    (hau : G.Adj a u) (hT : SCCutsPre.IsCut G d u none T)
    (hbal : SCCutsPre.IsBal d none 4 T) :
    SCCutsPre.IsBal d (some a) 4 (SCCutsPre.fwdPart d T a) := by
  let F := SCCutsPre.fwdPart d T a
  have hmiss_eq : ∀ v ∈ F.S, SCCutsPre.missing d (some a) F v = SCCutsPre.missing d none T v := by
    intro v hv
    have hvT : v ∈ T.S := (mem_filter.mp hv).1
    have hpred : ∀ k : Fin (d + 1), [k] <+: v → T.lab [k] ≠ a := (mem_filter.mp hv).2
    by_cases hv0 : v = []
    · subst hv0
      have ha_ex : ∃ k : Fin (d + 1), [k] ∈ T.S ∪ T.P ∧ T.lab [k] = a := by
        rcases hT.complete [] hvT a (by rw [hT.root_lab]; exact hau.symm) with
          ⟨hne, _⟩ | ⟨_, hpre⟩ | ⟨k, hk, hlab⟩
        · exact absurd rfl hne
        · cases hpre
        · exact ⟨k, hk, hlab⟩
      obtain ⟨k₀, hk₀, hlab₀⟩ := ha_ex
      have hk_uniq : ∀ k : Fin (d + 1), [k] ∈ T.S ∪ T.P → T.lab [k] = a → k = k₀ :=
        fun k hk hl => hT.kids_inj [] k k₀ hk hk₀ (hl.trans hlab₀.symm)
      have hset : (univ.filter fun i : Fin (d + 1) => [i] ∈ F.S ∪ F.P) =
          (univ.filter fun i : Fin (d + 1) => [i] ∈ T.S ∪ T.P).erase k₀ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_erase, mem_union, F, SCCutsPre.fwdPart]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨fun heq => h2 i (List.prefix_refl _) (heq ▸ hlab₀), Or.inl h1⟩
          · exact ⟨fun heq => h2 i (List.prefix_refl _) (heq ▸ hlab₀), Or.inr h1⟩
        · rintro ⟨hne, h1 | h1⟩
          · refine Or.inl ⟨h1, fun k hk hl => ?_⟩
            have hki : k = i := by
              obtain ⟨r, hr⟩ := hk
              cases r with
              | nil => simp at hr; exact hr
              | cons _ _ => simp at hr
            exact hne (hk_uniq i (mem_union.mpr (Or.inl h1)) (hki ▸ hl))
          · refine Or.inr ⟨h1, fun k hk hl => ?_⟩
            have hki : k = i := by
              obtain ⟨r, hr⟩ := hk
              cases r with
              | nil => simp at hr; exact hr
              | cons _ _ => simp at hr
            exact hne (hk_uniq i (mem_union.mpr (Or.inr h1)) (hki ▸ hl))
      have hkid : SCCutsPre.kidCount d F [] = SCCutsPre.kidCount d T [] - 1 := by
        simp only [SCCutsPre.kidCount, List.nil_append, hset]
        exact card_erase_of_mem (mem_filter.mpr ⟨mem_univ k₀, hk₀⟩)
      have hpos : 1 ≤ SCCutsPre.kidCount d T [] :=
        card_pos.mpr ⟨k₀, mem_filter.mpr ⟨mem_univ k₀, hk₀⟩⟩
      unfold SCCutsPre.missing SCCutsPre.slotCount
      simp only [reduceCtorEq, and_false, ↓reduceIte, true_and, hkid]
      omega
    · have hkid : SCCutsPre.kidCount d F v = SCCutsPre.kidCount d T v := by
        unfold SCCutsPre.kidCount
        congr 1; ext i
        simp only [mem_filter, mem_univ, true_and, mem_union, F, SCCutsPre.fwdPart]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact Or.inl h1
          · exact Or.inr h1
        · have hpre_i : ∀ k : Fin (d + 1), [k] <+: v ++ [i] → [k] <+: v := by
            intro k hk
            cases v with
            | nil => exact absurd rfl hv0
            | cons j vs =>
              simp only [List.cons_append, List.cons_prefix_cons, List.nil_prefix, and_true] at hk ⊢
              exact hk
          rintro (h1 | h1)
          · exact Or.inl ⟨h1, fun k hk => hpred k (hpre_i k hk)⟩
          · exact Or.inr ⟨h1, fun k hk => hpred k (hpre_i k hk)⟩
      unfold SCCutsPre.missing SCCutsPre.slotCount
      simp only [hv0, false_and, ↓reduceIte, hkid]
  have hrel_sub : ∀ v ∈ F.S, SCCutsPre.relDepths d (some a) F v ⊆ SCCutsPre.relDepths d none T v := by
    intro v hv x hx
    unfold SCCutsPre.relDepths at hx ⊢
    rcases mem_union.mp hx with hP | hS
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hP
      obtain ⟨hγP, hvγ⟩ := mem_filter.mp hγ
      exact mem_union_left _ (mem_image.mpr ⟨γ, mem_filter.mpr ⟨(mem_filter.mp hγP).1, hvγ⟩, rfl⟩)
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hS
      obtain ⟨hγS, hvγ, hmiss⟩ := mem_filter.mp hγ
      rw [hmiss_eq γ hγS] at hmiss
      exact mem_union_right _ (mem_image.mpr ⟨γ, mem_filter.mpr ⟨(mem_filter.mp hγS).1, hvγ, hmiss⟩, rfl⟩)
  intro v hv a' ha' b' hb'
  exact hbal v (mem_filter.mp hv).1 a' (hrel_sub v hv ha') b' (hrel_sub v hv hb')

private lemma balanced_layT_of_isBal {V : Type} [Fintype V] [DecidableEq V] {n K : ℕ}
    {u : V} {T : SCCutsPre.Cut V (n + 1)} (hbal : SCCutsPre.IsBal (n + 1) (some u) K T) :
    Balanced K (CompT11.layT T) := by
  by_cases h0 : [] ∈ T.S
  · exact CompT11.N.treeOf_balanced_t11 T hbal (T.S.sup List.length + 1)
      (fun γ hγ => Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hγ)) _ [] h0 (by simp)
  · unfold CompT11.layT
    rw [CompT11.treeOf_not_mem_t11 T h0]
    trivial

private lemma balanced_cutC {V : Type} [Fintype V] [DecidableEq V] {d K : ℕ}
    (P : DirectedProblem V d) {T : SCCutsPre.Cut V d}
    (h : ∀ (hd : d = d - 1 + 1), Balanced K (CompT11.layT (cast (congrArg (SCCutsPre.Cut V) hd) T))) :
    Balanced K (CompT11.layT (D8.cutC P T)) := by
  unfold D8.cutC
  split
  · rename_i hd; exact h hd
  · unfold CompT11.layT
    have h0 : ([] : List (Fin (d - 1 + 1 + 1))) ∉ (∅ : Finset _) := notMem_empty _
    rw [CompT11.treeOf_not_mem_t11 _ h0]
    trivial

private lemma cutC_truncCut {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : d = d - 1 + 1) (T : SCCutsPre.Cut V d) (r : ℕ) :
    cast (congrArg (SCCutsPre.Cut V) hd) (SCLevels.truncCut T r) =
      SCLevels.truncCut (cast (congrArg (SCCutsPre.Cut V) hd) T) r := by
  generalize h : d - 1 + 1 = d' at hd
  subst hd; rfl

private lemma isBal_cast {V : Type} [Fintype V] [DecidableEq V] {d d' K : ℕ}
    (h : d = d') {pre : Option V} {T : SCCutsPre.Cut V d}
    (hbal : SCCutsPre.IsBal d pre K T) :
    SCCutsPre.IsBal d' pre K (cast (congrArg (SCCutsPre.Cut V) h) T) := by
  subst h; exact hbal

/-- Child-slot label injectivity on a `Cut`, sufficient for `arm_injective`. -/
def KidsInj {V : Type} {d : ℕ} (T : SCCutsPre.Cut V d) : Prop :=
  ∀ (γ : List (Fin (d + 1))) (i j : Fin (d + 1)),
    γ ++ [i] ∈ T.S ∪ T.P → γ ++ [j] ∈ T.S ∪ T.P →
    T.lab (γ ++ [i]) = T.lab (γ ++ [j]) → i = j

private lemma kidsInj_truncCut {V : Type} [DecidableEq V] {d : ℕ} {T : SCCutsPre.Cut V d}
    (hT : KidsInj T) (r : ℕ) : KidsInj (SCLevels.truncCut T r) := by
  intro γ i j hi hj hlab
  have hsub : ∀ δ, δ ∈ (SCLevels.truncCut T r).S ∪ (SCLevels.truncCut T r).P → δ ∈ T.S ∪ T.P := by
    intro δ hδ
    simp only [SCLevels.truncCut, mem_union, mem_filter] at hδ ⊢
    rcases hδ with ⟨h1, _⟩ | (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inl h1
  exact hT γ i j (hsub _ hi) (hsub _ hj) hlab

private lemma kidsInj_cast {V : Type} {d d' : ℕ} (h : d = d') {T : SCCutsPre.Cut V d}
    (hT : KidsInj T) : KidsInj (cast (congrArg (SCCutsPre.Cut V) h) T) := by
  subst h; exact hT

private lemma cut_bal_and_kidsInj {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)
    (hw : x.P.live w) (i : D6.Index d x.t) :
    (∃ u : x.V, SCCutsPre.IsBal d (some u) 4 (D6.cut x w i (D6.physical x w i))) ∧
    KidsInj (D6.cut x w i (D6.physical x w i)) := by
  cases hl : D6.physical x w i with
  | none =>
    refine ⟨⟨D6.vertex x w i.st, ?_⟩, fun γ a b ha => by simp [D6.cut, D6.pin] at ha⟩
    simp [D6.cut, D6.pin, SCCutsPre.IsBal]
  | some a =>
    unfold D6.cut
    dsimp only
    split
    · refine ⟨⟨D6.vertex x w a.1, ?_⟩, fun γ a' b ha => by simp [D6.pin] at ha⟩
      simp [D6.pin, SCCutsPre.IsBal]
    · cases hsr : D4.slotRoot x w a.1 a.2 with
      | none =>
        rename_i hW
        exfalso; apply hW
        unfold D6.weight; dsimp only; rw [hsr]
      | some u =>
        have hbare := (SC.KID.bare_path_simple x.P w).1 hw
        have hlt : a.1 ≤ x.t := by
          cases i with
          | inr q =>
            simp only [D6.physical, Option.some.injEq] at hl
            subst hl; exact Nat.le_of_lt_succ q.1.isLt
          | inl p =>
            simp only [D6.physical, D6.request] at hl
            split at hl
            · rename_i hcond
              simp only [Option.bind_eq_some_iff] at hl
              obtain ⟨_, _, hl⟩ := hl
              split at hl
              · cases hl; exact hcond.1.le
              · contradiction
            · contradiction
        have hvS : D6.vertex x w a.1 ∈ x.P.S := (SCB25.bare_path_props x.P w hbare).1 a.1 hlt
        have hadj : x.P.GS.Adj (D6.vertex x w a.1) u := by
          unfold D4.slotRoot at hsr
          obtain ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp hsr
          split at he
          · cases he
            exact ⟨(x.P.slot_adj _ _ _ _ hy).1, hvS, by assumption⟩
          · contradiction
        have horig := (D6.original_spec x hd u).1
        have hfwd_cut : SCCutsPre.IsCut x.P.GS d u (some (D6.vertex x w a.1))
            (D6.forward x (D6.vertex x w a.1) u) :=
          SCCutsPivot.N.cut_piv_aux.isCut_fwdPart hadj horig.cut
        have hfwd_bal : SCCutsPre.IsBal d (some (D6.vertex x w a.1)) 4
            (D6.forward x (D6.vertex x w a.1) u) :=
          isBal_fwdPart x.P.GS hadj horig.cut horig.bal
        have htree_eq : D6.tree x w a = D6.forward x (D6.vertex x w a.1) u := by
          unfold D6.tree; rw [hsr]
        cases i with
        | inr q =>
          exact ⟨⟨D6.vertex x w a.1, htree_eq ▸ hfwd_bal⟩, htree_eq ▸ hfwd_cut.kids_inj⟩
        | inl p =>
          have hstop : SCCutsPre.IsCut x.P.GS d u (some (D6.vertex x w a.1))
              (SCCutsPre.N.cut_ext_aux.stopAt (D6.tree x w a) (D6.marked x w (.inl p) a)) := by
            rw [htree_eq]
            exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hfwd_cut
          by_cases hr0 : SCTransport.rIdx d (D6.weight x w (.inl p) (some a)) = 0
          · rw [hr0]
            constructor
            · refine ⟨D6.vertex x w a.1, fun v hv => ?_⟩
              have hv0 := (SCCutsPre.N.cut_bal_aux.mem_balCut_S.1 hv).1
              simp [SCLevels.truncCut] at hv0
            · intro γ i' j' hi'
              have hlen1 : 1 ≤ (γ ++ [i']).length := by simp
              have hsub : γ ++ [i'] ∈ (SCLevels.truncCut
                  (SCCutsPre.N.cut_ext_aux.stopAt (D6.tree x w a) (D6.marked x w (.inl p) a)) 0).S ∪
                (SCLevels.truncCut
                  (SCCutsPre.N.cut_ext_aux.stopAt (D6.tree x w a) (D6.marked x w (.inl p) a)) 0).P := by
                rcases mem_union.mp hi' with hS | hP
                · exact mem_union.mpr (Or.inl (SCCutsPre.N.cut_bal_aux.mem_balCut_S.1 hS).1)
                · rcases SCCutsPre.N.cut_bal_aux.mem_balCut_P.1 hP with ⟨h1, _⟩ | ⟨h1, _, _⟩
                  · exact mem_union.mpr (Or.inr h1)
                  · exact mem_union.mpr (Or.inl h1)
              simp only [SCLevels.truncCut, mem_union, mem_filter] at hsub
              rcases hsub with ⟨_, hlt0⟩ | (⟨_, hle0⟩ | ⟨_, heq0⟩) <;> omega
          · have htrunc := isCut_trunc hstop (Nat.pos_of_ne_zero hr0)
            have hbalcut := SCCutsPre.N.cut_bal_aux.balCut_isCut (by omega : 1 ≤ d) htrunc
            exact ⟨⟨D6.vertex x w a.1,
              SCCutsPre.N.cut_bal_aux.balCut_isBal (by omega : 1 ≤ d) htrunc⟩,
              hbalcut.kids_inj⟩

/-- Every D8 slot tree `D8.T0D (D8.slot x w i n)` is `4`-balanced (`Balanced 4`). -/
theorem slot_balanced {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
    (i : D6.Index d x.t) (n : ℕ) :
    Balanced 4 (D8.T0D (D8.slot x w i n)) := by
  unfold D8.T0D D8.slot
  dsimp only
  apply balanced_cutC
  intro hd'
  rw [cutC_truncCut hd', layT_truncCut_eq_cap]
  apply balanced_cap (by decide : 1 ≤ 4)
  obtain ⟨⟨u, hbal⟩, _⟩ := cut_bal_and_kidsInj hd x w hw i
  exact balanced_layT_of_isBal (isBal_cast hd' hbal)

theorem slot_kidsInj {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
    (i : D6.Index d x.t) (n : ℕ) :
    KidsInj (D8.slot x w i n).c := by
  unfold D8.slot D8.cutC
  dsimp only
  split
  · rename_i hd'
    exact kidsInj_cast hd' (kidsInj_truncCut (cut_bal_and_kidsInj hd x w hw i).2 n)
  · intro γ a b ha; simp at ha

private lemma wordOf_append {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (T : SCCutsPre.Cut V (n + 1)) :
    ∀ (γ : List (Fin (n + 1 + 1))) (p q : Pos n),
      CompT11.wordOf T γ (p ++ q) = (CompT11.wordOf T γ p).bind (fun γ' => CompT11.wordOf T γ' q)
  | γ, [], q => rfl
  | γ, j :: p, q => by
      simp only [List.cons_append, CompT11.wordOf, Option.bind_assoc]
      congr 1; funext i
      exact wordOf_append T (γ ++ [i]) p q

private lemma mapM_id_eq_some {α : Type*} :
    ∀ (l : List (Option α)) (vs : List α), l.mapM id = some vs →
      l.length = vs.length ∧ ∀ k < l.length, l[k]? = some (vs[k]?)
  | [], vs, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | a :: l, vs, h => by
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, rfl, rest, hrest, rfl⟩ := h
      obtain ⟨hlen, hget⟩ := mapM_id_eq_some l rest hrest
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      cases k with
      | zero => simp
      | succ k => exact hget k (by simp at hk; omega)

private lemma armOf_length {V : Type*} {n : ℕ} {u : V} {lab : Pos n → Option V}
    {p : Pos n} {A : List V} (h : SCShort.armOf u lab p = some A) :
    A.length = p.length + 2 ∧ ∀ k ≤ p.length, lab (p.take k) = A[k + 1]? := by
  unfold SCShort.armOf at h
  cases hm : ((List.range (p.length + 1)).map fun k => lab (p.take k)).mapM id with
  | none => simp [hm] at h
  | some vs =>
    simp only [hm, Option.some.injEq] at h
    subst h
    obtain ⟨hlen, hget⟩ := mapM_id_eq_some _ vs hm
    simp only [List.length_map, List.length_range] at hlen hget
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    have hidx := hget k (by omega)
    simp only [List.getElem?_map, List.getElem?_range (show k < p.length + 1 by omega),
      Option.map_some, Option.some.injEq] at hidx
    simpa using hidx

/-- Arm injectivity on any slot whose cut satisfies `KidsInj`: a vertex arm
uniquely determines its tree position `p : Pos (d - 1)` (interior or leaf). -/
theorem arm_injective {d : ℕ} (_hd : 2 ≤ d) (x : Instc d) {D : D8.SlotD x.V d}
    (hk : KidsInj D.c) {p q : Pos (d - 1)} {A : List ℕ}
    (hp : D8.arm x D p = some A) (hq : D8.arm x D q = some A) : p = q := by
  unfold D8.arm at hp hq
  obtain ⟨Ap, hAp, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨Aq, hAq, hmap⟩ := Option.map_eq_some_iff.mp hq
  have hvEnc_inj : Function.Injective (ConcreteC.vEnc (V := x.V)) := fun a b hab => by
    have := congrArg (ConcreteC.vDec x.P) hab
    simpa [ConcreteC.vDec_vEnc] using this
  have hAeq : Ap = Aq := List.map_injective_iff.mpr hvEnc_inj hmap.symm
  subst hAeq
  obtain ⟨hlen_p, htake_p⟩ := armOf_length hAp
  obtain ⟨hlen_q, htake_q⟩ := armOf_length hAq
  have hlen : p.length = q.length := by omega
  have hpref : ∀ k ≤ p.length, p.take k = q.take k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk'
      have hprev := ih (by omega)
      have hpk : p.take (k + 1) = p.take k ++ [p[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hqk : q.take (k + 1) = q.take k ++ [q[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hlab_eq : CompT11.layLab D.c (p.take (k + 1)) = CompT11.layLab D.c (q.take (k + 1)) := by
        rw [htake_p (k + 1) hk', htake_q (k + 1) (by omega)]
      have hsome : (CompT11.layLab D.c (p.take (k + 1))).isSome := by
        rw [htake_p (k + 1) hk']; simp [show k + 1 + 1 < Ap.length by omega]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hv1 : CompT11.layLab D.c (p.take k ++ [p[k]'(by omega)]) = some v := by
        rwa [← hpk]
      have hv2 : CompT11.layLab D.c (p.take k ++ [q[k]'(by omega)]) = some v := by
        rw [hprev, ← hqk, ← hlab_eq, hv]
      have hwd : ∀ (j : Fin (d - 1 + 1)),
          CompT11.layLab D.c (p.take k ++ [j]) = some v →
          ∃ γ i, CompT11.wordOf D.c [] (p.take k) = some γ ∧
            CompT11.slotOf D.c γ j = some i ∧ D.c.lab (γ ++ [i]) = v := by
        intro j hj
        unfold CompT11.layLab at hj
        obtain ⟨δ, hδ, rfl⟩ := Option.map_eq_some_iff.mp hj
        rw [wordOf_append] at hδ
        obtain ⟨γ, hγ, hstep⟩ := Option.bind_eq_some_iff.mp hδ
        simp only [CompT11.wordOf] at hstep
        obtain ⟨i, hi, hδeq⟩ := Option.bind_eq_some_iff.mp hstep
        cases hδeq
        exact ⟨γ, i, hγ, hi, rfl⟩
      obtain ⟨γ1, i1, hγ1, hi1, hl1⟩ := hwd _ hv1
      obtain ⟨γ2, i2, hγ2, hi2, hl2⟩ := hwd _ hv2
      have hγeq : γ1 = γ2 := Option.some.inj (hγ1.symm.trans hγ2)
      subst hγeq
      have hieq : i1 = i2 :=
        hk γ1 i1 i2 (CompT11.slotOf_mem_t11 D.c hi1) (CompT11.slotOf_mem_t11 D.c hi2)
          (hl1.trans hl2.symm)
      subst hieq
      have hjeq : p[k]'(by omega) = q[k]'(by omega) :=
        CompT11.slotOf_inj_t11 D.c hi1 hi2
      rw [hpk, hqk, hprev, hjeq]
  have hfull := hpref p.length le_rfl
  rwa [List.take_length, hlen, List.take_length] at hfull

theorem arm_length_eq {d : ℕ} (x : Instc d) (D : D8.SlotD x.V d)
    {p : Pos (d - 1)} {A : List ℕ} (hp : D8.arm x D p = some A) :
    p.length + 2 = A.length := by
  unfold D8.arm at hp
  obtain ⟨Ap, hAp, rfl⟩ := Option.map_eq_some_iff.mp hp
  rw [List.length_map, (armOf_length hAp).1]

end SlotBalance

/-! ## 2. Real-valued projection bounds (unrestricted spins, explicit constants) -/

section RealProjBounds

lemma sp_mem01 {n : ℕ} (σ : Pos n → Bool) (γ : Pos n) : 0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := by
  cases h : σ γ <;> simp [sp, bv, h]

lemma bK_real_mem01 (b : Bool) : 0 ≤ bK (𝕜 := ℝ) b ∧ bK (𝕜 := ℝ) b ≤ 1 := by
  cases b <;> simp [bK]

lemma fwdV_le_four_fifths {d : ℕ} (hd : 2 ≤ d) {q : Fin d → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    0 ≤ SCAng.fwdV (lamc d) q ∧ SCAng.fwdV (lamc d) q ≤ 4 / 5 := by
  have hlam0 : 0 ≤ lamc d := (lamc_pos hd).le
  have hlam4 : lamc d ≤ 4 := CriticalCounting.lamC_le_four hd
  have hp0 : 0 ≤ ∏ i, (1 - q i) := prod_nonneg fun i _ => by linarith [(hq i).2]
  have hp1 : ∏ i, (1 - q i) ≤ 1 := prod_le_one₀ (fun i _ => by linarith [(hq i).2])
    (fun i _ => by linarith [(hq i).1])
  have hx0 : 0 ≤ lamc d * ∏ i, (1 - q i) := mul_nonneg hlam0 hp0
  have hx4 : lamc d * ∏ i, (1 - q i) ≤ 4 := by nlinarith
  unfold SCAng.fwdV
  refine ⟨div_nonneg hx0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma fullV_real_mem01 {n : ℕ} (hd : 2 ≤ n + 1) : ∀ (h : ℕ) (x : Pos n → ℝ),
    (∀ γ, 0 ≤ x γ ∧ x γ ≤ 1) → 0 ≤ fullV (𝕜 := ℝ) h x ∧ fullV (𝕜 := ℝ) h x ≤ 1
  | 0, x, hx => by simpa [fullV] using hx []
  | h + 1, x, hx => by
      have heq : fullV (𝕜 := ℝ) (h + 1) x =
          SCAng.fwdV (lamc (n + 1)) (fun i => fullV (𝕜 := ℝ) h (fun δ => x (i :: δ))) := by
        simp [fullV, psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]
      rw [heq]
      exact Bridge.fwdV_mem01 (lamc_pos hd).le fun i =>
        fullV_real_mem01 hd h _ (fun γ => hx _)

lemma fullV_real_le_four_fifths {n : ℕ} (hd : 2 ≤ n + 1) : ∀ (h : ℕ) (x : Pos n → ℝ),
    (∀ γ, γ.length = h → 0 ≤ x γ ∧ x γ ≤ 4 / 5) →
    0 ≤ fullV (𝕜 := ℝ) h x ∧ fullV (𝕜 := ℝ) h x ≤ 4 / 5
  | 0, x, hx => by simpa [fullV] using hx [] rfl
  | h + 1, x, hx => by
      have heq : fullV (𝕜 := ℝ) (h + 1) x =
          SCAng.fwdV (lamc (n + 1)) (fun i => fullV (𝕜 := ℝ) h (fun δ => x (i :: δ))) := by
        simp [fullV, psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]
      rw [heq]
      refine fwdV_le_four_fifths hd fun i => ?_
      have hi := fullV_real_le_four_fifths hd h (fun δ => x (i :: δ)) (fun γ hγ => hx (i :: γ) (by simp [hγ]))
      exact ⟨hi.1, hi.2.trans (by norm_num)⟩

private lemma cutAt_sub_leaf_imp_eq {n : ℕ} : ∀ (T : PTree n) (a v : Pos n),
    T.sub v ≠ some .leaf → (cutAt T a).sub v = some .leaf → v = a
  | .leaf, a, [], hne, _ => absurd rfl hne
  | .leaf, a, _ :: _, _, h => by cases a <;> simp [cutAt, PTree.sub] at h
  | .node c, [], [], _, _ => rfl
  | .node c, [], _ :: _, _, h => by simp [cutAt, PTree.sub] at h
  | .node c, _ :: _, [], _, h => by simp [cutAt] at h
  | .node c, i :: a, j :: v, hne, h => by
      simp only [cutAt, sub] at h hne ⊢
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte] at h
        exact congrArg (j :: ·) (cutAt_sub_leaf_imp_eq (c j) a v hne h)
      · simp only [if_neg hji] at h
        exact absurd h hne

lemma tf_mem01 {n : ℕ} (hd : 2 ≤ n + 1) (T : PTree n) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1)
    (v : Pos n) :
    0 ≤ tf T σ ov v ∧ tf T σ ov v ≤ 1 := by
  cases ov with
  | none => exact Bridge.occ_mem hd T (sp_mem01 σ) v
  | some ap =>
    obtain ⟨h0, h1⟩ := hov ap.1 ap.2 rfl
    simp only [tf, tvO]
    exact Bridge.occ_mem hd (cutAt T ap.1) (fun δ => by
      split_ifs
      · exact ⟨h0, h1⟩
      · exact sp_mem01 σ δ) v

lemma tf_le_four_fifths_of_node {n : ℕ} (hd : 2 ≤ n + 1) (T : PTree n) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    {v : Pos n} {c : Fin (n + 1) → PTree n} (hv : T.sub v = some (.node c)) :
    0 ≤ tf T σ ov v ∧ tf T σ ov v ≤ 4 / 5 := by
  cases ov with
  | none =>
    simp only [tf, tv]
    rw [Bridge.occ_node hv]
    exact fwdV_le_four_fifths hd fun i => Bridge.occ_mem hd T (sp_mem01 σ) _
  | some ap =>
    obtain ⟨a, pa⟩ := ap
    obtain ⟨h0, h45⟩ := hov a pa rfl
    have hσ01 : ∀ δ, 0 ≤ (if δ = a then pa else sp σ δ) ∧ (if δ = a then pa else sp σ δ) ≤ 1 := by
      intro δ
      split_ifs
      · exact ⟨h0, h45.trans (by norm_num)⟩
      · exact sp_mem01 σ δ
    simp only [tf, tvO]
    cases hs : (cutAt T a).sub v with
    | none => simp [Bridge.occ, hs]; norm_num
    | some s =>
      cases s with
      | leaf =>
        have hva : v = a := cutAt_sub_leaf_imp_eq T a v (by rw [hv]; simp) hs
        subst hva
        simp [Bridge.occ, hs, Bridge.val, h0, h45]
      | node c' =>
        rw [Bridge.occ_node hs]
        exact fwdV_le_four_fifths hd fun i => Bridge.occ_mem hd (cutAt T a) hσ01 _

lemma abs_hK_real_le {n : ℕ} (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ γ, γ.length = h + 1 → 0 ≤ t γ ∧ t γ ≤ 4 / 5) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    0 ≤ hK (𝕜 := ℝ) h t τ k ∧ hK (𝕜 := ℝ) h t τ k ≤ 5 := by
  have hnum := fullV_real_mem01 hd h (fun δ => bK (𝕜 := ℝ) (τ (k :: δ))) (fun _ => bK_real_mem01 _)
  have hden := fullV_real_le_four_fifths hd h (fun δ => t (k :: δ))
    (fun γ hγ => ht (k :: γ) (by simp [hγ]))
  unfold hK
  constructor
  · exact div_nonneg (by linarith [hnum.2]) (by linarith [hden.2])
  · rw [div_le_iff₀ (by linarith [hden.2])]; linarith [hnum.1, hden.2]

lemma abs_k2F_real_le {n : ℕ} (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ γ, γ.length = h + 1 → 0 ≤ t γ ∧ t γ ≤ 4 / 5) (τ : Pos n → Bool)
    (j : Fin (n + 1)) (s : Pos n) :
    |k2F (𝕜 := ℝ) h t τ j s| ≤ 25 * (5 : ℝ) ^ (n + 1) := by
  have hfv := fullV_real_le_four_fifths hd (h + 1) t ht
  have hfj := fullV_real_le_four_fifths hd h (fun δ => t (j :: δ))
    (fun γ hγ => ht (j :: γ) (by simp [hγ]))
  have hprod_lt : 0 ≤ ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℝ) h t τ k ∧
      ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℝ) h t τ k ≤ (5 : ℝ) ^ (n + 1) := by
    refine ⟨prod_nonneg fun k _ => (abs_hK_real_le hd h t ht τ k).1, ?_⟩
    calc ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℝ) h t τ k
        ≤ ∏ _k ∈ univ.filter (· < j), (5 : ℝ) :=
          prod_le_prod₀ (fun k _ => (abs_hK_real_le hd h t ht τ k).1)
            (fun k _ => (abs_hK_real_le hd h t ht τ k).2)
      _ = (5 : ℝ) ^ (univ.filter (· < j)).card := by rw [prod_const]
      _ ≤ (5 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num)
          ((card_le_card (filter_subset _ _)).trans (by simp))
  have hprod_all : 0 ≤ ∏ k : Fin (n + 1), hK (𝕜 := ℝ) h t (Function.update τ s true) k :=
    prod_nonneg fun k _ => (abs_hK_real_le hd h t ht _ k).1
  have hden_ge : (1 / 5 : ℝ) ≤ (1 - fullV (𝕜 := ℝ) (h + 1) t) +
      fullV (𝕜 := ℝ) (h + 1) t * ∏ k, hK (𝕜 := ℝ) h t (Function.update τ s true) k := by
    have : 0 ≤ fullV (𝕜 := ℝ) (h + 1) t *
        ∏ k, hK (𝕜 := ℝ) h t (Function.update τ s true) k := mul_nonneg hfv.1 hprod_all
    linarith [hfv.2]
  have hnum_le : |-(fullV (𝕜 := ℝ) (h + 1) t * (1 - fullV (𝕜 := ℝ) (h + 1) t) /
      (1 - fullV (𝕜 := ℝ) h (fun δ => t (j :: δ)))) *
      ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℝ) h t τ k| ≤ 5 * (5 : ℝ) ^ (n + 1) := by
    rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (mul_nonneg hfv.1 (by linarith [hfv.2])),
      abs_of_pos (by linarith [hfj.2] : 0 < 1 - fullV (𝕜 := ℝ) h (fun δ => t (j :: δ))),
      abs_of_nonneg hprod_lt.1]
    have hfrac : fullV (𝕜 := ℝ) (h + 1) t * (1 - fullV (𝕜 := ℝ) (h + 1) t) /
        (1 - fullV (𝕜 := ℝ) h (fun δ => t (j :: δ))) ≤ 5 := by
      rw [div_le_iff₀ (by linarith [hfj.2])]; nlinarith [hfv.1, hfv.2, hfj.2]
    exact mul_le_mul hfrac hprod_lt.2 hprod_lt.1 (by norm_num)
  unfold k2F
  rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hden_ge),
    div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden_ge)]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (n + 1)]

lemma abs_blkA_real_le {n : ℕ} (hd : 2 ≤ n + 1) : ∀ (L : ℕ) (t : Pos n → ℝ),
    (∀ γ, γ.length = L → 0 ≤ t γ ∧ t γ ≤ 4 / 5) → ∀ (τ : Pos n → Bool) (s : Pos n),
    |blkA (𝕜 := ℝ) L t τ s| ≤ (25 * (5 : ℝ) ^ (n + 1)) ^ L
  | 0, t, _, τ, s => by
      cases s <;> simp [blkA]
  | L + 1, t, ht, τ, [] => by
      simp only [blkA, abs_zero]; positivity
  | L + 1, t, ht, τ, j :: s' => by
      rw [blkA, abs_mul, pow_succ']
      exact mul_le_mul
        (abs_k2F_real_le hd L t ht τ j (j :: s'))
        (abs_blkA_real_le hd L (fun δ => t (j :: δ))
          (fun γ hγ => ht (j :: γ) (by simp [hγ])) (fun δ => τ (j :: δ)) s')
        (abs_nonneg _) (by positivity)

lemma card_leaves_full {n : ℕ} : ∀ (h : ℕ), (SC.Proj.leaves (PTree.full h : PTree n)).card = (n + 1) ^ h
  | 0 => by simp [PTree.full, SC.Proj.leaves]
  | h + 1 => by
      simp only [PTree.full, SC.Proj.leaves, pow_succ']
      rw [card_biUnion]
      · simp only [card_image_of_injective _ (List.cons_injective), card_leaves_full h,
          sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        obtain ⟨b, _, hEq⟩ := mem_image.mp hy
        exact hij (List.cons.inj hEq).1.symm

lemma card_nodes_full_le {n : ℕ} (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ), (nodes (PTree.full h : PTree n)).card + 1 ≤ (n + 1) ^ h
  | 0 => by simp [PTree.full, nodes]
  | h + 1 => by
      simp only [PTree.full, nodes, pow_succ']
      have h1 : (insert ([] : Pos n) (univ.biUnion fun i : Fin (n + 1) =>
          (nodes (PTree.full h : PTree n)).image (List.cons i))).card ≤
          1 + (n + 1) * (nodes (PTree.full h : PTree n)).card := by
        refine (card_insert_le _ _).trans ?_
        rw [add_comm]
        refine Nat.add_le_add_left (card_biUnion_le.trans ?_) 1
        calc ∑ _i : Fin (n + 1), ((nodes (PTree.full h : PTree n)).image _).card
            ≤ ∑ _i : Fin (n + 1), (nodes (PTree.full h : PTree n)).card :=
              sum_le_sum fun _ _ => card_image_le
          _ = (n + 1) * (nodes (PTree.full h : PTree n)).card := by simp
      have ih := card_nodes_full_le hd h
      have hmul : (n + 1) * ((nodes (PTree.full h : PTree n)).card + 1) ≤ (n + 1) * (n + 1) ^ h :=
        Nat.mul_le_mul_left (n + 1) ih
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

lemma card_nodes_le_pow_mx {n : ℕ} (hd : 2 ≤ n + 1) {B : ℕ} (s : PTree n) (hs : s.mx ≤ B) :
    (nodes s).card ≤ (n + 1) ^ B := by
  have hsub : nodes s ⊆ nodes (PTree.full B : PTree n) := by
    have haux : ∀ (t : PTree n) (k : ℕ), t.mx ≤ k → nodes t ⊆ nodes (PTree.full k : PTree n) := by
      intro t
      induction t with
      | leaf => intro _ _; simp [nodes]
      | node c ih =>
        intro k hk
        cases k with
        | zero => rw [mx_node] at hk; omega
        | succ k =>
          intro γ hγ
          simp only [nodes, PTree.full, mem_insert, mem_biUnion, mem_univ, true_and, mem_image] at hγ ⊢
          rcases hγ with rfl | ⟨i, δ, hδ, rfl⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨i, δ, ?_, rfl⟩
            have hi : (c i).mx ≤ k := by
              have h1 := Finset.le_sup (f := fun j => (c j).mx) (mem_univ i)
              rw [mx_node] at hk; omega
            exact ih i k hi hδ
    exact haux s B hs
  exact (card_le_card hsub).trans (Nat.le_of_succ_le (card_nodes_full_le hd B))

private lemma abs_poisC_real_le {n : ℕ} (hd : 2 ≤ n + 1) {S : Finset (Pos n)} {k : ℕ}
    (hS : S.card ≤ k) {Wb : ℝ} (hWb : 0 ≤ Wb) (W : hcΩ (tG n) S → ℝ) (hW : ∀ I, |W I| ≤ Wb)
    (I : Finset (Pos n)) (z : Pos n) :
    |poisC W I z| ≤ 2 * ((1 + 2 * (k : ℝ)) * (5 * ((n + 1 : ℕ) : ℝ)) ^ (2 * k) * Wb) := by
  have hPC := hc_poissonConst_explicit (𝕜 := ℝ) (tG n) hd hS
  have hWn : ‖W‖ ≤ Wb := (pi_norm_le_iff_of_nonneg hWb).2 fun J => by
    rw [Real.norm_eq_abs]; exact hW J
  have hg : ‖poissonSolve (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W‖ ≤
      (1 + 2 * (k : ℝ)) * (5 * ((n + 1 : ℕ) : ℝ)) ^ (2 * k) * Wb :=
    (norm_poissonSolve_le _ _ _ W).trans (mul_le_mul hPC hWn (norm_nonneg _) (by positivity))
  have hgExt : ∀ J, |gExt (tG n) (poissonSolve (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1)))
      (hcAgree (tG n) S) S W) J| ≤
      (1 + 2 * (k : ℝ)) * (5 * ((n + 1 : ℕ) : ℝ)) ^ (2 * k) * Wb := fun J => by
    unfold gExt
    split_ifs with hJ
    · exact (norm_le_pi_norm _ ⟨J, hJ⟩).trans hg
    · rw [abs_zero]; positivity
  unfold poisC
  exact (abs_sub _ _).trans (by linarith [hgExt (insert z (I.erase z)), hgExt (I.erase z)])

/-- Explicit real bound constant for `blkC` and `lastC` at height `L ≤ B`. -/
def projC (d L B : ℕ) : ℝ :=
  2 * ((1 + 2 * ((d : ℝ) ^ B)) * (5 * (d : ℝ)) ^ (2 * d ^ B) *
    (1 + (d : ℝ) ^ L * (25 * (5 : ℝ) ^ d) ^ L))

lemma projC_nonneg (d L B : ℕ) : 0 ≤ projC d L B := by unfold projC; positivity

lemma abs_blkC_real_le {n : ℕ} (hd : 2 ≤ n + 1) {L B : ℕ} (hLB : L ≤ B) (t : Pos n → ℝ)
    (ht : ∀ γ, 0 ≤ t γ ∧ t γ ≤ 1)
    (ht45 : ∀ γ, γ.length = L → 0 ≤ t γ ∧ t γ ≤ 4 / 5)
    (σ : Pos n → Bool) (z : Pos n) :
    |blkC (𝕜 := ℝ) L t σ z| ≤ projC (n + 1) L B := by
  have hA := abs_blkA_real_le hd L t ht45 σ
  have hS : (blkFree L σ).card ≤ (n + 1) ^ B :=
    ((card_le_card (filter_subset _ _)).trans (Nat.le_of_succ_le (card_nodes_full_le hd L))).trans
      (Nat.pow_le_pow_right (by omega) hLB)
  unfold blkC projC
  have hcast : (((n + 1) ^ B : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ B := by push_cast; rfl
  rw [← hcast]
  refine abs_poisC_real_le hd hS (by positivity) _ (fun J => ?_) _ z
  unfold blkW
  have hF := fullV_real_mem01 hd L t ht
  have h1 : |fullV (𝕜 := ℝ) L t - bK (𝕜 := ℝ) (blkSpin L σ J.1 [])| ≤ 1 := by
    have hb := bK_real_mem01 (blkSpin L σ J.1 [])
    rw [abs_le]; constructor <;> linarith [hF.1, hF.2, hb.1, hb.2]
  have h2 : |∑ s ∈ SC.Proj.leaves (PTree.full L : PTree n), blkA (𝕜 := ℝ) L t σ s *
      (t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L σ J.1) s)) - bK (𝕜 := ℝ) (σ s))| ≤
      ((n + 1 : ℕ) : ℝ) ^ L * (25 * (5 : ℝ) ^ (n + 1)) ^ L := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ SC.Proj.leaves (PTree.full L : PTree n), |blkA (𝕜 := ℝ) L t σ s *
          (t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L σ J.1) s)) - bK (𝕜 := ℝ) (σ s))|
        ≤ ∑ _s ∈ SC.Proj.leaves (PTree.full L : PTree n), (25 * (5 : ℝ) ^ (n + 1)) ^ L := by
          refine sum_le_sum fun s _ => ?_
          rw [abs_mul]
          have hy : |t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L σ J.1) s)) -
              bK (𝕜 := ℝ) (σ s)| ≤ 1 := by
            have hu := bK_real_mem01 (parS false (blkSpin L σ J.1) s)
            have hv := bK_real_mem01 (σ s)
            have hts := ht s
            have h3 : 0 ≤ t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L σ J.1) s)) :=
              mul_nonneg hts.1 (by linarith)
            have h4 : t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L σ J.1) s)) ≤ 1 := by nlinarith
            rw [abs_le]; constructor <;> linarith
          exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (hA s)
      _ = ((SC.Proj.leaves (PTree.full L : PTree n)).card : ℝ) * (25 * (5 : ℝ) ^ (n + 1)) ^ L := by
          rw [sum_const, nsmul_eq_mul]
      _ = ((n + 1 : ℕ) : ℝ) ^ L * (25 * (5 : ℝ) ^ (n + 1)) ^ L := by
          rw [card_leaves_full]; push_cast; rfl
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma abs_lastC_real_le {n : ℕ} (hd : 2 ≤ n + 1) {L B : ℕ} (s : PTree n) (hs : s.mx ≤ B)
    (σ : Pos n → Bool) (z : Pos n) :
    |lastC s σ z| ≤ projC (n + 1) L B := by
  have hS : (lastFree s σ).card ≤ (n + 1) ^ B :=
    (card_le_card (filter_subset _ _)).trans (card_nodes_le_pow_mx hd s hs)
  unfold lastC projC
  have hcast : (((n + 1) ^ B : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ B := by push_cast; rfl
  rw [← hcast]
  refine (abs_poisC_real_le hd hS zero_le_one _ (fun J => ?_) _ z).trans ?_
  · unfold lastW
    have hv := Bridge.val_mem hd s (sp σ) (sp_mem01 σ)
    have hbv : 0 ≤ bv (lastSpin s σ J.1 []) ∧ bv (lastSpin s σ J.1 []) ≤ 1 := by
      unfold bv; split_ifs <;> norm_num
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hbv.1, hbv.2]
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma shell_tf_le_four_fifths {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} {T : PTree n}
    {isReg : Pos n → Bool} (hok : PiecesOK L T isReg) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    {r : Pos n} (hr : isReg r = true) (γ : Pos n) (hγ : γ.length = L) :
    0 ≤ tf T σ ov (r ++ γ) ∧ tf T σ ov (r ++ γ) ≤ 4 / 5 := by
  obtain ⟨s, hs, hmn⟩ := hok r hr
  obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := s) γ (by omega)
  obtain ⟨c, hc⟩ := mn_pos_iff.1 (by omega : 1 ≤ sv.mn)
  subst hc
  have hsub : T.sub (r ++ γ) = some (.node c) := by
    rw [sub_append _ _ hs]; exact hsv
  exact tf_le_four_fifths_of_node hd T σ ov hov hsub

lemma abs_bA_real_le {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} {T : PTree n}
    {isReg : Pos n → Bool} (hok : PiecesOK L T isReg) (σu : Bool) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    {r : Pos n} (hr : isReg r = true) (s : Pos n) :
    |bA L T ov σu σ r s| ≤ (25 * (5 : ℝ) ^ (n + 1)) ^ L := by
  unfold bA
  split_ifs
  · rw [abs_zero]; positivity
  · exact abs_blkA_real_le hd L _ (shell_tf_le_four_fifths hd hok σ ov hov hr) _ s

lemma abs_bC_real_le {n : ℕ} (hd : 2 ≤ n + 1) {L B : ℕ} (hLB : L ≤ B) {T : PTree n}
    {isReg : Pos n → Bool} (hok : PiecesOK L T isReg) (σu : Bool) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    {r : Pos n} (hr : isReg r = true) (γ : Pos n) :
    |bC L T ov σu σ r γ| ≤ projC (n + 1) L B := by
  unfold bC
  split_ifs
  · rw [abs_zero]; exact projC_nonneg _ _ _
  · exact abs_blkC_real_le hd hLB _
      (fun δ => tf_mem01 hd T σ ov (fun a pa h => ⟨(hov a pa h).1, (hov a pa h).2.trans (by norm_num)⟩) _)
      (shell_tf_le_four_fifths hd hok σ ov hov hr) _ γ

private lemma abs_expQ_real_le {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} {T : PTree n}
    {isReg : Pos n → Bool} (hok : PiecesOK L T isReg) (σu : Bool) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (a : Pos n) : ∀ (f : ℕ) (r : Pos n),
    |expQ L T isReg ov σu σ f r a| ≤ (25 * (5 : ℝ) ^ (n + 1)) ^ (a.length - r.length)
  | 0, _ => by simp only [expQ, abs_zero]; positivity
  | f + 1, r => by
      simp only [expQ]
      split_ifs with heq hcond
      · rw [abs_one]; exact one_le_pow₀ (by
          have : (1 : ℝ) ≤ (5 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
          linarith)
      · obtain ⟨hpre, hreg, hlen⟩ := hcond
        rw [abs_mul]
        have htake_len : (a.take (r.length + L)).length = r.length + L := by
          rw [List.length_take]; omega
        have hstep := abs_bA_real_le hd hok σu σ ov hov hreg ((a.take (r.length + L)).drop r.length)
        have hih := abs_expQ_real_le hd hok σu σ ov hov a f (a.take (r.length + L))
        rw [htake_len] at hih
        calc _ ≤ (25 * (5 : ℝ) ^ (n + 1)) ^ L * (25 * (5 : ℝ) ^ (n + 1)) ^ (a.length - (r.length + L)) :=
              mul_le_mul hstep hih (abs_nonneg _) (by positivity)
          _ = (25 * (5 : ℝ) ^ (n + 1)) ^ (L + (a.length - (r.length + L))) := (pow_add _ _ _).symm
          _ = (25 * (5 : ℝ) ^ (n + 1)) ^ (a.length - r.length) := by congr 1; omega
      · rw [abs_zero]; positivity

lemma abs_k3Q_real_le {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} {T : PTree n}
    {isReg : Pos n → Bool} (hok : PiecesOK L T isReg) (σu : Bool) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (a : Pos n) :
    |k3Q L T isReg ov σu σ a| ≤ (25 * (5 : ℝ) ^ (n + 1)) ^ a.length := by
  simpa [k3Q] using abs_expQ_real_le hd hok σu σ ov hov a (a.length + 1) []

private lemma abs_expC_real_le {n : ℕ} (hd : 2 ≤ n + 1) {L B : ℕ} (hLB : L ≤ B) {T : PTree n}
    {isReg : Pos n → Bool} (hok : PiecesOK L T isReg) (σu : Bool) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (hdepth : ∀ r, (r = [] ∨ ∃ r0 s0 : Pos n, isReg r0 = true ∧ s0.length = L ∧ r = r0 ++ s0) →
      isReg r = false → ∀ s, T.sub r = some s → s.mx ≤ B)
    (z : Pos n) : ∀ (f : ℕ) (r : Pos n),
    (r = [] ∨ ∃ r0 s0 : Pos n, isReg r0 = true ∧ s0.length = L ∧ r = r0 ++ s0) →
    |expC L T isReg ov σu σ f r z| ≤
      projC (n + 1) L B * (25 * (5 : ℝ) ^ (n + 1)) ^ (z.length - r.length) := by
  have hbase1 : (1 : ℝ) ≤ 25 * (5 : ℝ) ^ (n + 1) := by
    have : (1 : ℝ) ≤ (5 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num); linarith
  have hRHS : ∀ k : ℕ, 0 ≤ projC (n + 1) L B * (25 * (5 : ℝ) ^ (n + 1)) ^ k :=
    fun k => mul_nonneg (projC_nonneg _ _ _) (by positivity)
  intro f
  induction f with
  | zero => intro r _; simp only [expC, abs_zero]; exact hRHS _
  | succ f ih =>
    intro r hroot
    simp only [expC]
    by_cases hpre : r <+: z
    · rw [if_pos hpre]
      by_cases hreg : isReg r = true
      · rw [if_pos hreg]
        by_cases hlt : z.length < r.length + L
        · rw [if_pos hlt]
          exact (abs_bC_real_le hd hLB hok σu σ ov hov hreg _).trans
            (le_mul_of_one_le_right (projC_nonneg _ _ _) (one_le_pow₀ hbase1))
        · rw [if_neg hlt]
          by_cases hov_hit : ov.map Prod.fst = some (z.take (r.length + L))
          · rw [if_pos hov_hit, abs_zero]; exact hRHS _
          · rw [if_neg hov_hit, abs_mul]
            have htake_len : (z.take (r.length + L)).length = r.length + L := by
              rw [List.length_take]; omega
            have hrr' : r <+: z.take (r.length + L) := List.prefix_take_iff.mpr ⟨hpre, by omega⟩
            obtain ⟨s0, hs0⟩ := hrr'
            have hs0L : s0.length = L := by
              have := congrArg List.length hs0
              rw [List.length_append, htake_len] at this; omega
            have hstep := abs_bA_real_le hd hok σu σ ov hov hreg ((z.take (r.length + L)).drop r.length)
            have hih := ih (z.take (r.length + L)) (Or.inr ⟨r, s0, hreg, hs0L, hs0.symm⟩)
            rw [htake_len] at hih
            calc _ ≤ (25 * (5 : ℝ) ^ (n + 1)) ^ L *
                  (projC (n + 1) L B * (25 * (5 : ℝ) ^ (n + 1)) ^ (z.length - (r.length + L))) :=
                  mul_le_mul hstep hih (abs_nonneg _) (by positivity)
              _ = projC (n + 1) L B *
                  ((25 * (5 : ℝ) ^ (n + 1)) ^ L * (25 * (5 : ℝ) ^ (n + 1)) ^ (z.length - (r.length + L))) := by
                  ring
              _ = projC (n + 1) L B * (25 * (5 : ℝ) ^ (n + 1)) ^ (z.length - r.length) := by
                  rw [← pow_add]; congr 2; omega
      · rw [if_neg hreg]
        have hnr : isReg r = false := by simpa using hreg
        unfold lC
        split_ifs
        · rw [abs_zero]; exact hRHS _
        · split
          · rename_i s hs
            exact (abs_lastC_real_le hd (L := L) s (hdepth r hroot hnr s hs) _ _).trans
              (le_mul_of_one_le_right (projC_nonneg _ _ _) (one_le_pow₀ hbase1))
          · rw [abs_zero]; exact hRHS _
    · rw [if_neg hpre, abs_zero]; exact hRHS _

lemma stopOK_false {n : ℕ} (L b : ℕ) (T0 : PTree n) :
    StopOK L b T0 (fun _ => false) := fun _ h => by simp at h

lemma actT_false {n : ℕ} (b : ℕ) (T0 : PTree n) (st : Pos n → Bool) :
    actT b T0 (fun _ => false) st = promAt T0 st := by
  have hshort : ∀ (t : PTree n), shortAt b t (fun _ => false) = t := by
    intro t
    induction t with
    | leaf => rfl
    | node c ih => simp only [shortAt, Bool.false_eq_true, ↓reduceIte]; congr 1; funext i; exact ih i
  unfold actT; rw [hshort]

lemma pN_le_four_fifths {n : ℕ} (hd : 2 ≤ n + 1) : 0 ≤ pN n ∧ pN n ≤ 4 / 5 := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  unfold pN
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

theorem abs_z4KOrig_le {n : ℕ} (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (ω : ℝ) (g : Option ℕ) {T0 : PTree n} (hbal : Balanced 4 T0) (J : ℕ → Fin (n + 1))
    (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    ‖SCShort.z4KOrig L b Bbuf ω g T0 J st σu σ z‖ ≤
      projC (n + 1) L (4 * (L + b + 1)) * (25 * (5 : ℝ) ^ (n + 1)) ^ z.length := by
  have hstop := stopOK_false L b T0
  have hok : PiecesOK L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) := by
    simpa [actT_false] using layout_pieces_ok hL hb T0 (fun _ => false) hstop st
  have hdepth : ∀ r, (r = [] ∨ ∃ r0 s0 : Pos n, isRegOf L b T0 (fun _ => false) r0 = true ∧
      s0.length = L ∧ r = r0 ++ s0) →
      isRegOf L b T0 (fun _ => false) r = false → ∀ s, (promAt T0 st).sub r = some s →
        s.mx ≤ 4 * (L + b + 1) := by
    intro r hroot hnr s hs
    have := nonreg_mx_k6 hL hbal hstop st hroot hnr (by simpa [actT_false] using hs)
    exact this
  have hk3 : ∀ (ov : Option (Pos n × ℝ)),
      (∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5) →
      |k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σ z| ≤
        projC (n + 1) L (4 * (L + b + 1)) * (25 * (5 : ℝ) ^ (n + 1)) ^ z.length := by
    intro ov hov
    unfold k3C
    split_ifs
    · simpa using abs_expC_real_le hd (by omega : L ≤ 4 * (L + b + 1)) hok σu σ ov hov hdepth z
        (z.length + 1) [] (Or.inl rfl)
    · rw [abs_zero]; exact mul_nonneg (projC_nonneg _ _ _) (by positivity)
  unfold SCShort.z4KOrig
  cases g with
  | none =>
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hk3 none (fun _ _ h => by cases h)
  | some g0 =>
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold k4C
    cases SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun _ => False) with
    | a => rw [abs_zero]; exact mul_nonneg (projC_nonneg _ _ _) (by positivity)
    | b => exact hk3 none (fun _ _ h => by cases h)
    | d => exact hk3 none (fun _ _ h => by cases h)
    | c => exact hk3 (some (k4a L Bbuf ω g0 J, pN n)) (fun _ _ h => by
        cases h; exact pN_le_four_fifths hd)

lemma k4a_length_le {n : ℕ} {L Bbuf g : ℕ} (hL : 1 ≤ L) {ω : ℝ} (hω : 0 ≤ ω)
    (J : ℕ → Fin (n + 1)) :
    (k4a L Bbuf ω g J).length ≤ g := by
  simp only [k4a, SC.Phi.K4.chainPath, List.length_map, List.length_range, la, lamK]
  have h1 : ((L * ⌊((1 - ω) * (g : ℝ) - 4 * (Bbuf : ℝ) - 4 - 1) / (L : ℝ)⌋₊ : ℕ) : ℝ) ≤ g := by
    push_cast
    by_cases hneg : ((1 - ω) * (g : ℝ) - 4 * (Bbuf : ℝ) - 4 - 1) / (L : ℝ) ≤ 0
    · rw [Nat.floor_eq_zero.mpr (by linarith : ((1 - ω) * (g : ℝ) - 4 * (Bbuf : ℝ) - 4 - 1) / (L : ℝ) < 1)]
      simp
    · push Not at hneg
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      have hfl := Nat.floor_le hneg.le
      have hmul := mul_le_mul_of_nonneg_left hfl hLpos.le
      rw [mul_div_cancel₀ _ hLpos.ne'] at hmul
      have hωg : (1 - ω) * (g : ℝ) ≤ g := by nlinarith [Nat.cast_nonneg (α := ℝ) g]
      linarith [Nat.cast_nonneg (α := ℝ) Bbuf]
  exact_mod_cast h1

theorem abs_z4UOrig_le {n : ℕ} (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ω : ℝ} (hω : 0 ≤ ω) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) :
    ‖SCShort.z4UOrig L b Bbuf ω g T0 J st σu σ‖ ≤
      2 + (25 * (5 : ℝ) ^ (n + 1)) ^ g := by
  have hstop := stopOK_false L b T0
  have hok : PiecesOK L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) := by
    simpa [actT_false] using layout_pieces_ok hL hb T0 (fun _ => false) hstop st
  unfold SCShort.z4UOrig
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold k4U
  have hbase1 : (1 : ℝ) ≤ 25 * (5 : ℝ) ^ (n + 1) := by
    have : (1 : ℝ) ≤ (5 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num); linarith
  cases SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) with
  | a =>
    have ht := Bridge.occ_mem hd (promAt T0 st) (sp_mem01 σ) []
    have hsp := sp_mem01 σ []
    have hy : |yT (tv (promAt T0 st) σ []) σu σ []| ≤ 1 := by
      unfold yT parS; simp only [↓reduceIte, tv]
      cases σu <;> simp only [bv, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self, mul_one, mul_zero] <;>
        (rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hsp.1, hsp.2])
    linarith [pow_nonneg (zero_le_one.trans hbase1) g]
  | b => rw [abs_zero]; positivity
  | d => rw [abs_zero]; positivity
  | c =>
    have ht1 := Bridge.occ_mem hd (promAt T0 st) (sp_mem01 σ) []
    have ht2 := tf_mem01 hd (promAt T0 st) σ (some (k4a L Bbuf ω g J, pN n))
      (fun _ _ h => by cases h; exact ⟨(pN_le_four_fifths hd).1, (pN_le_four_fifths hd).2.trans (by norm_num)⟩) []
    simp only [tf] at ht2
    have hvu : |1 - bv σu| ≤ 1 := by unfold bv; split_ifs <;> norm_num
    have hdiff : |(tv (promAt T0 st) σ [] - tvO (promAt T0 st) σ (k4a L Bbuf ω g J) (pN n) []) *
        (1 - bv σu)| ≤ 1 := by
      rw [abs_mul]
      have hd1 : |tv (promAt T0 st) σ [] - tvO (promAt T0 st) σ (k4a L Bbuf ω g J) (pN n) []| ≤ 1 := by
        simp only [tv]; rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
      exact (mul_le_mul hd1 hvu (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hQ := (abs_k3Q_real_le hd hok σu σ (some (k4a L Bbuf ω g J, pN n))
      (fun _ _ h => by cases h; exact pN_le_four_fifths hd) (k4a L Bbuf ω g J)).trans
      (pow_le_pow_right₀ hbase1 (k4a_length_le hL hω J))
    have hy : |yT (pN n) σu σ (k4a L Bbuf ω g J)| ≤ 1 := by
      have hp := pN_le_four_fifths hd
      have hsp := sp_mem01 σ (k4a L Bbuf ω g J)
      unfold yT
      cases parS σu σ (k4a L Bbuf ω g J) <;>
        simp only [bv, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self, mul_one, mul_zero] <;>
        (rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hsp.1, hsp.2])
    have hmul : |k3Q L (promAt T0 st) (isRegOf L b T0 (fun _ => false))
        (some (k4a L Bbuf ω g J, pN n)) σu σ (k4a L Bbuf ω g J) *
        yT (pN n) σu σ (k4a L Bbuf ω g J)| ≤ (25 * (5 : ℝ) ^ (n + 1)) ^ g := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hQ
    exact (abs_add_le _ _).trans (by linarith [hdiff, hmul])

lemma abs_trD_le {n : ℕ} (hd : 2 ≤ n + 1) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    |trD σu σ z| ≤ 1 := by
  have hsp := sp_mem01 σ z
  have hlam : 0 < lamc (n + 1) := lamc_pos hd
  have hbeta : 0 ≤ betaC n ∧ betaC n ≤ 1 := by
    unfold betaC
    exact ⟨div_nonneg hlam.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hpar : 0 ≤ 1 - bv (parS σu σ z) ∧ 1 - bv (parS σu σ z) ≤ 1 := by
    unfold bv; split_ifs <;> norm_num
  have hprod : 0 ≤ ∏ i : Fin (n + 1), (1 - sp σ (z ++ [i])) ∧
      ∏ i : Fin (n + 1), (1 - sp σ (z ++ [i])) ≤ 1 :=
    ⟨prod_nonneg fun i _ => by linarith [(sp_mem01 σ (z ++ [i])).2],
     prod_le_one₀ (fun i _ => by linarith [(sp_mem01 σ (z ++ [i])).2])
       (fun i _ => by linarith [(sp_mem01 σ (z ++ [i])).1])⟩
  have h2 : 0 ≤ betaC n * (1 - bv (parS σu σ z)) * ∏ i : Fin (n + 1), (1 - sp σ (z ++ [i])) ∧
      betaC n * (1 - bv (parS σu σ z)) * ∏ i : Fin (n + 1), (1 - sp σ (z ++ [i])) ≤ 1 :=
    ⟨mul_nonneg (mul_nonneg hbeta.1 hpar.1) hprod.1,
     (mul_le_mul (mul_le_mul hbeta.2 hpar.2 hpar.1 zero_le_one) hprod.2 hprod.1 (by norm_num)).trans (by norm_num)⟩
  unfold trD
  rw [abs_le]; constructor <;> linarith [hsp.1, hsp.2, h2.1, h2.2]

end RealProjBounds

/-! ## 3. Uniform `D8.before` bounds for all non-`.z4` rows -/

section BeforeBounds
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => plan hd Q ε h

private lemma condE_occB_mem01 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d' : ℕ) (hd' : 2 ≤ d')
    (B : Finset V) (v : V) (σ : V → Bool) :
    0 ≤ SCCutsPre.condE (SCCutsPre.muC G d') B (SCCutsPre.occB v) σ ∧
    SCCutsPre.condE (SCCutsPre.muC G d') B (SCCutsPre.occB v) σ ≤ 1 := by
  have hw0 : ∀ τ, 0 ≤ SCProb.hcWeight G (fun _ => lamc d') τ := fun τ => by
    unfold SCProb.hcWeight
    split_ifs
    · exact prod_nonneg fun _ _ => (lamc_pos hd').le
    · exact le_rfl
  have hμ : ∀ τ, 0 ≤ SCCutsPre.muC G d' τ := fun τ =>
    div_nonneg (hw0 τ) (sum_nonneg fun _ _ => hw0 _)
  have hocc : ∀ τ, 0 ≤ SCCutsPre.occB v τ ∧ SCCutsPre.occB v τ ≤ 1 := fun τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hnum0 : 0 ≤ ∑ τ, if (∀ z ∈ B, τ z = σ z) then SCCutsPre.muC G d' τ * SCCutsPre.occB v τ else 0 :=
    sum_nonneg fun τ _ => by
      split_ifs
      · exact mul_nonneg (hμ τ) (hocc τ).1
      · exact le_rfl
  have hden0 : 0 ≤ ∑ τ, if (∀ z ∈ B, τ z = σ z) then SCCutsPre.muC G d' τ else 0 :=
    sum_nonneg fun τ _ => by
      split_ifs
      · exact hμ τ
      · exact le_rfl
  have hle : (∑ τ, if (∀ z ∈ B, τ z = σ z) then SCCutsPre.muC G d' τ * SCCutsPre.occB v τ else 0) ≤
      ∑ τ, if (∀ z ∈ B, τ z = σ z) then SCCutsPre.muC G d' τ else 0 :=
    sum_le_sum fun τ _ => by
      split_ifs
      · exact mul_le_of_le_one_right (hμ τ) (hocc τ).2
      · exact le_rfl
  unfold SCCutsPre.condE
  constructor
  · exact div_nonneg hnum0 hden0
  · rcases eq_or_lt_of_le hden0 with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr hle

include hd in
private lemma fcCut_mem01 (a : x.V) (T : SCCutsPre.Cut x.V d) (σ : x.V → Bool) :
    0 ≤ SCLevels.fcCut x.P.GS d a T σ ∧ SCLevels.fcCut x.P.GS d a T σ ≤ 1 :=
  condE_occB_mem01 x.P.GS d hd _ _ _

private lemma d6_atDepth_abs_le (η : D6.Draw x) (i : D6.Index d x.t) (n : ℕ) :
    |D6.atDepth x w L₀ η i n| ≤ 1 := by
  unfold D6.atDepth
  cases hl : D6.physical x w i with
  | none => simp
  | some a =>
    dsimp only
    split_ifs
    · exact D6.direct_bound x w hd η.spin a
    · have hp : 0 ≤ SCStops.pD d ∧ SCStops.pD d ≤ 1 := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
        unfold SCStops.pD
        exact ⟨by positivity, (one_div_le_one_div_of_le zero_lt_one hd1).trans (by norm_num)⟩
      unfold SCLevels.rowT
      have ht := fcCut_mem01 hd x ((D6.actual x w L₀ η.status).F.apre (D6.vertex x w) i)
        (SCLevels.treeP ((D6.actual x w L₀ η.status).F.T i) ((D6.actual x w L₀ η.status).F.y i)
          ((D6.actual x w L₀ η.status).F.pm i) n) (ConcreteD.bv η.redraw)
      rw [abs_le]; constructor <;> linarith [hp.1, hp.2, ht.1, ht.2]

include hd in
private lemma nestS_abs_le (a : x.V) (T₁ T₂ : SCCutsPre.Cut x.V d) (σ : x.V → Bool) :
    |SCLevels.nestS x.P.GS d a T₁ T₂ σ| ≤ 1 := by
  unfold SCLevels.nestS
  have h1 := fcCut_mem01 hd x a T₁ σ
  have h2 := fcCut_mem01 hd x a T₂ σ
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma d6_rowS_abs_le (s : D6.Status x) (r : ℕ) (i : D6.Index d x.t)
    (k : Fin 3) (σ : x.V → Bool) :
    |SCLevels.rowS x.P.GS (D6.vertex x w) (D6.actual x w L₀ s).F r (i, k) σ| ≤ 1 := by
  unfold SCLevels.rowS
  fin_cases k <;> (simp only [SCLevels.chg3]; exact nestS_abs_le hd x _ _ _ σ)

private lemma d6_dlev_abs_le (s : D6.Status x) (r : ℕ) (i : D6.Index d x.t) (σ : x.V → Bool) :
    |Probe3LEVELS.Dlev (SCLevels.rowS x.P.GS (D6.vertex x w) (D6.actual x w L₀ s).F r) i σ| ≤ 3 := by
  unfold Probe3LEVELS.Dlev
  calc _ ≤ ∑ k : Fin 3, |SCLevels.rowS x.P.GS (D6.vertex x w) (D6.actual x w L₀ s).F r (i, k) σ| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, (1 : ℝ) := sum_le_sum fun k _ => d6_rowS_abs_le hd Q ε h x w s r i k σ
    _ = 3 := by simp

private lemma ind_abs_le (P : Prop) : 0 ≤ Probe3LEVELS.ind P ∧ Probe3LEVELS.ind P ≤ 1 := by
  unfold Probe3LEVELS.ind; split_ifs <;> norm_num

private lemma vacancy_norm_le (η : Ω L₀ p x) (pos : ℕ) :
    ‖D8.vacancy L₀ p x w η pos‖ ≤ 1 := by
  unfold D8.vacancy spinV
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- Unconditional explicit bound on `D8.before` for every `.fore` row (`≤ 3`). -/
theorem fore_before_norm_le (η : Ω L₀ p x) (I : IRec2 d) (r : RowD) (hr : r.ch = .fore)
    (i : D6.Index d x.t) :
    ‖D8.before L₀ p x w η I r i‖ ≤ 3 := by
  unfold D8.before
  simp only [hr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (vacancy_norm_le hd Q ε h p x w η r.pos)).trans ?_
  cases r.term with
  | static =>
    unfold D6.baseline; dsimp only
    split_ifs
    · rw [abs_zero]; norm_num
    · exact (d6_atDepth_abs_le hd Q ε h x w _ i _).trans (by norm_num)
  | shortJ =>
    unfold D6.shortJ D6.forecast; dsimp only
    split_ifs
    · exact (d6_atDepth_abs_le hd Q ε h x w _ i _).trans (by norm_num)
    · rw [abs_zero]; norm_num
  | n16A j =>
    unfold D6.incrementA; dsimp only
    split_ifs
    · rw [abs_zero]; norm_num
    · unfold SCLevels.rowA Probe3LEVELS.Aval
      rw [abs_mul, abs_mul]
      have h1 := ind_abs_le (j < (D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.R i)
      have h2 := ind_abs_le (ConcreteD.ellC (D6.actual x w L₀ (D6.observed x L₀ p η.1).status) i
        (ConcreteD.bv (D6.observed x L₀ p η.1).redraw) ≤ j)
      have h3 := ind_abs_le (SC.Phi.Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm
        ((D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.pos i) ≤ (j : ℕ∞))
      have hd1 : |Probe3LEVELS.ind (ConcreteD.ellC (D6.actual x w L₀ (D6.observed x L₀ p η.1).status) i
          (ConcreteD.bv (D6.observed x L₀ p η.1).redraw) ≤ j) -
          Probe3LEVELS.ind (SC.Phi.Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm
          ((D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.pos i) ≤ (j : ℕ∞))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      have h12 : |Probe3LEVELS.ind (j < (D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.R i)| *
          |Probe3LEVELS.ind (ConcreteD.ellC (D6.actual x w L₀ (D6.observed x L₀ p η.1).status) i
            (ConcreteD.bv (D6.observed x L₀ p η.1).redraw) ≤ j) -
          Probe3LEVELS.ind (SC.Phi.Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm
            ((D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.pos i) ≤ (j : ℕ∞))| ≤ 1 := by
        rw [abs_of_nonneg h1.1]; exact (mul_le_mul h1.2 hd1 (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hD := d6_dlev_abs_le hd Q ε h x w (D6.observed x L₀ p η.1).status j i
        (ConcreteD.bv (D6.observed x L₀ p η.1).redraw)
      exact (mul_le_mul h12 hD (abs_nonneg _) zero_le_one).trans (by norm_num)
  | n16E j =>
    unfold D6.incrementE; dsimp only
    split_ifs
    · rw [abs_zero]; norm_num
    · unfold SCLevels.rowE Probe3LEVELS.Eval
      rw [abs_mul, abs_neg, abs_mul]
      have h1 := ind_abs_le (j < (D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.R i)
      have h2 := ind_abs_le (SC.Phi.Geo3.capFi x.P.GS (D6.vertex x w) (L₀).Cp x.t
          ((D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.pos i) ≤ (j : ℕ∞) ∧
        (j : ℕ∞) < SC.Phi.Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm
          ((D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.pos i))
      have h12 : |Probe3LEVELS.ind (j < (D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.R i)| *
          |Probe3LEVELS.ind (SC.Phi.Geo3.capFi x.P.GS (D6.vertex x w) (L₀).Cp x.t
            ((D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.pos i) ≤ (j : ℕ∞) ∧
          (j : ℕ∞) < SC.Phi.Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm
            ((D6.actual x w L₀ (D6.observed x L₀ p η.1).status).F.pos i))| ≤ 1 := by
        rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]
        exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans (by norm_num)
      have hD := d6_dlev_abs_le hd Q ε h x w (D6.observed x L₀ p η.1).status j i
        (ConcreteD.bv (D6.observed x L₀ p η.1).redraw)
      exact (mul_le_mul h12 hD (abs_nonneg _) zero_le_one).trans (by norm_num)
  | _ => rw [abs_zero]; norm_num

private lemma u4_termVal_norm_le {A : ℕ → ℂ} {ρ ℓ R : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, ‖A n‖ ≤ M) (c : CTerm) (hc : c ≠ .z4) :
    ‖(SC.KID.RowSplitKind.u4 A ρ ℓ R).termVal 0 c‖ ≤ 4 * M := by
  cases c with
  | z4 => exact absurd rfl hc
  | static =>
    simp only [SC.KID.RowSplitKind.termVal]; linarith [hA ℓ]
  | u4E h' j =>
    cases h' with
    | zero =>
      simp only [SC.KID.RowSplitKind.termVal]
      have h1 : ∀ P : Prop, [Decidable P] → ‖if P then A j - A (j + 1) else 0‖ ≤ 2 * M := by
        intro P _; split_ifs
        · exact (norm_sub_le _ _).trans (by linarith [hA j, hA (j + 1)])
        · rw [norm_zero]; linarith
      exact (norm_sub_le _ _).trans (by linarith [h1 (ρ ≤ j), h1 (ℓ ≤ j)])
    | succ _ => simp only [SC.KID.RowSplitKind.termVal, norm_zero]; linarith
  | _ => simp only [SC.KID.RowSplitKind.termVal, norm_zero]; linarith

private lemma u2_termVal_norm_le {A : ℕ → ℂ} {ρ S ℓ N R : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, ‖A n‖ ≤ M) (c : CTerm) (hc : c ≠ .z4) :
    ‖(SC.KID.RowSplitKind.u2 A ρ S ℓ N R).termVal 0 c‖ ≤ 4 * M := by
  cases c with
  | z4 => exact absurd rfl hc
  | static =>
    simp only [SC.KID.RowSplitKind.termVal]
    split_ifs <;> linarith [hA S, hA ℓ]
  | u2lo =>
    simp only [SC.KID.RowSplitKind.termVal]
    split_ifs
    · exact (norm_sub_le _ _).trans (by linarith [hA ρ, hA S])
    · exact (norm_sub_le _ _).trans (by linarith [hA ρ, hA ℓ])
    · rw [norm_zero]; linarith
  | u2hi j =>
    simp only [SC.KID.RowSplitKind.termVal]
    have hdiff : ‖A j - A (j + 1)‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hA j, hA (j + 1)])
    split_ifs
    · exact (norm_sub_le _ _).trans (by linarith)
    · rw [sub_zero]; linarith
    · rw [zero_sub, norm_neg]; linarith
    · rw [sub_zero, norm_zero]; linarith
    · rw [norm_zero]; linarith
  | _ => simp only [SC.KID.RowSplitKind.termVal, norm_zero]; linarith

include h in
lemma omegaK4_nonneg : 0 ≤ (D0.layout hd ε).omegaK4 := by
  change 0 ≤ ConcreteCA1.L.omegaT d (D0.early hd ε)
  have hp := ConcreteCA1.L.paramOK_T hd (D0.early_pos hd h)
  linarith [hp.pos, hp.two_le]

include hd in
private lemma d_eq_succ : d - 1 + 1 = d := by omega

/-- Unconditional explicit bound on `D8.before` for every `.stop` row (`r.term ≠ .z4`). -/
theorem stop_before_norm_le (η : Ω L₀ p x) (I : IRec2 d) (r : RowD)
    (hr : r.ch = .stop) (i : D6.Index d x.t) :
    ‖D8.before L₀ p x w η I r i‖ ≤
      4 * (2 + (25 * (5 : ℝ) ^ d) ^ (D5.stopGap I.base r.pos)) := by
  have hA : ∀ n, ‖D8.atDepth L₀ p x w η I r i n none‖ ≤
      2 + (25 * (5 : ℝ) ^ d) ^ (D5.stopGap I.base r.pos) := by
    intro n
    unfold D8.atDepth D8.link
    simp only [hr]
    have hd' : 2 ≤ (d - 1) + 1 := by omega
    have hL : 1 ≤ (D6.Grid L₀ p x).Lblk := le_trans (by decide) (Lblk_ge_eight hd ε)
    have hb : 2 ≤ (D6.Grid L₀ p x).bblk := bblk_ge_two hd ε
    have hω : 0 ≤ (D6.Grid L₀ p x).omegaK4 := omegaK4_nonneg hd ε h
    have hbd := abs_z4UOrig_le hd' hL hb (Bbuf := (D6.Grid L₀ p x).Bbuf) hω (D5.stopGap I.base r.pos)
      (D8.T0D (D8.slot x w i n)) (D8.slot x w i n).J
      (D8.marks x (D8.slot x w i n)
        (D8.terminals x (D6.Grid L₀ p x) (D8.slot x w i n) none ∪
         D8.terminals x (D6.Grid L₀ p x) (D8.slot x w i n) none)
        (D8.status L₀ p x w η i))
      (decide ((D8.slot x w i n).u ∈ (D6.observed x L₀ p η.1).spin))
      (D8.sigTD (D8.slot x w i n) (D6.observed x L₀ p η.1).spin)
    have hrhs : (2 : ℝ) + (25 * (5 : ℝ) ^ (d - 1 + 1)) ^ (D5.stopGap I.base r.pos) =
        2 + (25 * (5 : ℝ) ^ d) ^ (D5.stopGap I.base r.pos) := by rw [d_eq_succ hd]
    exact hbd.trans (le_of_eq hrhs)
  unfold D8.before
  simp only [hr]
  cases hc : r.term with
  | static =>
    exact u4_termVal_norm_le (by positivity) hA .static (by simp)
  | u4E h' j =>
    dsimp only
    split_ifs
    · exact u4_termVal_norm_le (by positivity) hA (.u4E 0 j) (by simp)
    · rw [norm_zero]; positivity
  | _ => rw [norm_zero]; positivity

private lemma endpoint_norm_le (r : RowD) (K : Option ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ g, ‖K g‖ ≤ M) :
    ‖D8.endpoint x w r K‖ ≤ 2 * M := by
  unfold D8.endpoint
  cases r.alt with
  | none => dsimp only; linarith [hK none]
  | some hp =>
    rcases hp with ⟨h', pos⟩
    dsimp only
    have hdiff : ‖K (some h') - K none‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hK (some h'), hK none])
    split_ifs
    · exact hdiff
    · rw [norm_neg]; exact hdiff
    · rw [norm_zero]; linarith

/-- Explicit bound on `D8.atDepth ... none` for `.phys`, `.aux`, and `.mat` rows
(unconditional for `.phys`/`.aux`; linear in `max bumpDerivMax 144` for `.mat`). -/
theorem short_atDepth_none_norm_le (hw : x.P.live w) (η : Ω L₀ p x) (I : IRec2 d)
    (r : RowD) (hr : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (i : D6.Index d x.t) (n : ℕ) :
    let K := D0.layout hd ε
    ‖D8.atDepth L₀ p x w η I r i n none‖ ≤
      2 * (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51) * 16 ^ (2 * (d + 1)) *
        projC d K.Lblk K.Blast * (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg r).length := by
  dsimp only
  let K := D0.layout hd ε
  let D := D8.slot x w i n
  have hbal : Balanced 4 (D8.T0D D) := slot_balanced hd x w hw i n
  have hkinj : KidsInj D.c := slot_kidsInj hd x w hw i n
  have hd' : 2 ≤ (d - 1) + 1 := by omega
  have hL : 1 ≤ K.Lblk := le_trans (by decide) (Lblk_ge_eight hd ε)
  have hb : 2 ≤ K.bblk := bblk_ge_two hd ε
  have hbase1 : (1 : ℝ) ≤ 25 * (5 : ℝ) ^ d := by
    have : (1 : ℝ) ≤ (5 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith
  have hheat : ∀ (z : Pos (d - 1)), D8.arm x D z = some (D4.mainLeg r) →
      ∀ (g : Option ℕ) (pm : D8.Dart x → Bool),
      ‖D8.heat x (D6.Grid L₀ p x) D none (D8.terminals x (D6.Grid L₀ p x) D none)
        (D6.observed x L₀ p η.1).spin g z pm‖ ≤
        projC d K.Lblk K.Blast * (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg r).length := by
    intro z hz g pm
    unfold D8.heat
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htr := abs_trD_le hd' (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
      (D8.sigTD D (D6.observed x L₀ p η.1).spin) z
    have hK := abs_z4KOrig_le hd' hL hb (Bbuf := K.Bbuf) (D6.Grid L₀ p x).omegaK4 g hbal D.J
      (D8.marks x D (D8.terminals x (D6.Grid L₀ p x) D none ∪ D8.terminals x (D6.Grid L₀ p x) D none)
        (fun e => if e.2 = D8.zVD D z then false else pm e))
      (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
      (D8.sigTD D (D6.observed x L₀ p η.1).spin) z
    have hrhs : projC (d - 1 + 1) K.Lblk (4 * (K.Lblk + K.bblk + 1)) *
        (25 * (5 : ℝ) ^ (d - 1 + 1)) ^ z.length =
        projC d K.Lblk K.Blast * (25 * (5 : ℝ) ^ d) ^ z.length := by
      congr 1
      · rw [d_eq_succ hd, ← Blast_eq hd ε]
      · exact congrArg (fun k => (25 * (5 : ℝ) ^ k) ^ z.length) (d_eq_succ hd)
    have hlen : z.length ≤ (D4.mainLeg r).length := by
      have := arm_length_eq x D hz; omega
    have hK' : ‖SCShort.z4KOrig K.Lblk K.bblk K.Bbuf K.omegaK4 g (D8.T0D D) D.J
        (D8.marks x D (D8.terminals x (D6.Grid L₀ p x) D none ∪ D8.terminals x (D6.Grid L₀ p x) D none)
          (fun e => if e.2 = D8.zVD D z then false else pm e))
        (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
        (D8.sigTD D (D6.observed x L₀ p η.1).spin) z‖ ≤
        projC d K.Lblk K.Blast * (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg r).length :=
      (hK.trans (le_of_eq hrhs)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase1 hlen) (projC_nonneg _ _ _))
    exact (mul_le_of_le_one_right (norm_nonneg _) htr).trans hK'
  have hch_ne : r.ch ≠ .fore ∧ r.ch ≠ .stop := by
    rcases hr with h1 | h1 | h1 <;> simp [h1]
  have hat : D8.atDepth L₀ p x w η I r i n none =
      ∑ z ∈ SC.Proj.nodes (D8.T0D D),
        if D8.arm x D z = some (D4.mainLeg r) then
          D8.endpoint x w r fun g =>
            D8.output L₀ p x η r D (D8.terminals x (D6.Grid L₀ p x) D none) z
              (D8.status L₀ p x w η i)
              (D8.heat x (D6.Grid L₀ p x) D none (D8.terminals x (D6.Grid L₀ p x) D none)
                (D6.observed x L₀ p η.1).spin g z)
        else 0 := by
    unfold D8.atDepth
    cases hc : r.ch with
    | fore => exact absurd hc hch_ne.1
    | stop => exact absurd hc hch_ne.2
    | phys => rfl
    | aux => rfl
    | mat => rfl
  rw [hat]
  -- At most one `z ∈ nodes (T0D D)` satisfies `arm x D z = some (D4.mainLeg r)`.
  by_cases hex : ∃ z ∈ SC.Proj.nodes (D8.T0D D), D8.arm x D z = some (D4.mainLeg r)
  · obtain ⟨z₀, hz₀_mem, hz₀_arm⟩ := hex
    have hsum : (∑ z ∈ SC.Proj.nodes (D8.T0D D),
        if D8.arm x D z = some (D4.mainLeg r) then
          D8.endpoint x w r fun g =>
            D8.output L₀ p x η r D (D8.terminals x (D6.Grid L₀ p x) D none) z
              (D8.status L₀ p x w η i)
              (D8.heat x (D6.Grid L₀ p x) D none (D8.terminals x (D6.Grid L₀ p x) D none)
                (D6.observed x L₀ p η.1).spin g z)
        else 0) =
        D8.endpoint x w r fun g =>
          D8.output L₀ p x η r D (D8.terminals x (D6.Grid L₀ p x) D none) z₀
            (D8.status L₀ p x w η i)
            (D8.heat x (D6.Grid L₀ p x) D none (D8.terminals x (D6.Grid L₀ p x) D none)
              (D6.observed x L₀ p η.1).spin g z₀) := by
      rw [Finset.sum_eq_single z₀]
      · rw [if_pos hz₀_arm]
      · intro z _ hne
        rw [if_neg fun h' => hne (arm_injective hd x hkinj h' hz₀_arm)]
      · intro hnot; exact absurd hz₀_mem hnot
    rw [hsum]
    set Mh := projC d K.Lblk K.Blast * (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg r).length
    have hMh : 0 ≤ Mh := mul_nonneg (projC_nonneg _ _ _) (by positivity)
    rcases hr with hch | hch | hch
    · simp only [hch, reduceCtorEq, ↓reduceIte]
      refine (endpoint_norm_le x w r _ (by positivity) fun g =>
        output_norm_le_phys_aux hd Q ε h p x η r (Or.inl hch) D _ z₀ _ _ hMh (hheat z₀ hz₀_arm g)).trans
        (le_of_eq (by dsimp only [Mh, K]; ring))
    · simp only [hch, reduceCtorEq, ↓reduceIte]
      refine (endpoint_norm_le x w r _ (by positivity) fun g =>
        output_norm_le_phys_aux hd Q ε h p x η r (Or.inr hch) D _ z₀ _ _ hMh (hheat z₀ hz₀_arm g)).trans
        (le_of_eq (by dsimp only [Mh, K]; ring))
    · simp only [hch, ↓reduceIte]
      refine (endpoint_norm_le x w r _ (by positivity) fun g =>
        output_norm_le hd Q ε h p x η r D _ z₀ _ _ hMh (hheat z₀ hz₀_arm g)).trans
        (le_of_eq (by dsimp only [Mh, K]; ring))
  · push Not at hex
    have hzero : (∑ z ∈ SC.Proj.nodes (D8.T0D D),
        if D8.arm x D z = some (D4.mainLeg r) then
          D8.endpoint x w r fun g =>
            D8.output L₀ p x η r D (D8.terminals x (D6.Grid L₀ p x) D none) z
              (D8.status L₀ p x w η i)
              (D8.heat x (D6.Grid L₀ p x) D none (D8.terminals x (D6.Grid L₀ p x) D none)
                (D6.observed x L₀ p η.1).spin g z)
        else 0) = 0 :=
      sum_eq_zero fun z hz => if_neg (hex z hz)
    rw [hzero, norm_zero]
    have hcoeff : 0 ≤ (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) := by
      split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcoeff) (by positivity))
      (projC_nonneg _ _ _)) (by positivity)

/-- Explicit bound on `D8.before` for `.phys`, `.aux`, and `.mat` rows (`r.term ≠ .z4`). -/
theorem short_before_norm_le (hw : x.P.live w) (η : Ω L₀ p x) (I : IRec2 d)
    (r : RowD) (hr : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (ht : r.term ≠ .z4)
    (i : D6.Index d x.t) :
    let K := D0.layout hd ε
    ‖D8.before L₀ p x w η I r i‖ ≤
      8 * (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51) * 16 ^ (2 * (d + 1)) *
        projC d K.Lblk K.Blast * (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg r).length := by
  dsimp only
  let K := D0.layout hd ε
  set M := 2 * (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51) * 16 ^ (2 * (d + 1)) *
    projC d K.Lblk K.Blast * (25 * (5 : ℝ) ^ d) ^ (D4.mainLeg r).length
  have hM : 0 ≤ M := by
    have hcoeff : 0 ≤ (if r.ch = .mat then 136 * max bumpDerivMax 144 else 51 : ℝ) := by
      split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcoeff) (by positivity))
      (projC_nonneg _ _ _)) (by positivity)
  have hA : ∀ n, ‖D8.atDepth L₀ p x w η I r i n none‖ ≤ M :=
    fun n => short_atDepth_none_norm_le hd Q ε h p x w hw η I r hr i n
  have hbef : ‖D8.before L₀ p x w η I r i‖ ≤ 4 * M := by
    rcases hr with hr | hr | hr <;>
      (unfold D8.before; simp only [hr]; split_ifs
       · linarith [hA (D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η.1).status) i)]
       · rw [norm_zero]; linarith
       · cases hc : r.term with
         | u2hi j =>
           dsimp only; split_ifs
           · exact u2_termVal_norm_le hM hA (.u2hi j) (by simp)
           · rw [norm_zero]; linarith
         | z4 => exact absurd hc ht
         | _ => dsimp only; exact u2_termVal_norm_le hM hA _ (by simp))
  linarith

end BeforeBounds

end CritFPTAS.CA1V2J.P25.altAgy.RowsBefore
end
