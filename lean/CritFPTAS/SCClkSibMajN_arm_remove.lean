import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsFinal
import CritFPTAS.SCGreenSplice
import CritFPTAS.SCChainN_mu_small

/-!
# SIB-MAJ node [ARM-REMOVE] `arm_remove`: proof of `ArmRemoveStmt d`

Source: `paper/parts/pathpairs.tex:93-104` (Lemma `armremove`); `proof/clocks.md:380`.
Frozen statement: `SCClkSibMajNodes.lean:65` (`SCClkSibMajDefs.lean:1847`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

section aux

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## §1. Structural properties of ordered paths `SCGen.opathsN` -/

/-- Vertices deleted in one ordered-deletion step lie in the closed neighbourhood of the parent
(`SCGenOrdPath.lean:92`). -/
private lemma sdiff_mem_kids_subset {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {R : Finset V} {x : V} {p : Finset V × V}
    (hp : p ∈ SCGen.kids (R.erase x) (ord R x)) :
    R \ p.1 ⊆ insert x (G.neighborFinset x) := by
  intro y hy
  rw [mem_sdiff] at hy
  by_cases hyx : y = x
  · subst hyx; exact mem_insert_self _ _
  · have hy' : y ∈ (R.erase x) \ p.1 := mem_sdiff.2 ⟨mem_erase.2 ⟨hyx, hy.1⟩, hy.2⟩
    have hyord : y ∈ ord R x := List.mem_toFinset.1 (SCChain.N.mu_kids_sdiff (ord R x) (R.erase x) hp hy')
    exact mem_insert_of_mem ((G.mem_neighborFinset x y).2 (((hord R x).2 y).1 hyord).2.2)

/-- Split properties of `Γ₁ ++ q :: Γ₂ ∈ opathsN`: containment in `R.erase u`, survival of `q.2`,
adjacency chain along `x₀ :: (Γ₁ ++ [q]).map Prod.snd`, and deletion bound `R \ q.1`. -/
private lemma opathsN_split_props {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) (q : Finset V × V) (Γ₂ : List (Finset V × V)) :
    ∀ (Γ₁ : List (Finset V × V)) (n : ℕ) (R : Finset V) (x₀ : V),
      Γ₁ ++ q :: Γ₂ ∈ SCGen.opathsN ord n R x₀ z →
        q.1 ⊆ R.erase ((x₀ :: Γ₁.map Prod.snd).getLast (by simp)) ∧
        q.2 ∈ q.1 ∧
        (x₀ :: (Γ₁ ++ [q]).map Prod.snd).IsChain G.Adj ∧
        R \ q.1 ⊆ (x₀ :: Γ₁.map Prod.snd).toFinset.biUnion
          (fun v => insert v (G.neighborFinset v)) := by
  intro Γ₁
  induction Γ₁ with
  | nil =>
    intro n R x₀ hmem
    cases n with
    | zero => simp [SCGen.opathsN] at hmem
    | succ m =>
      change q :: Γ₂ ∈ (if x₀ = z then [[]] else (SCGen.kids (R.erase x₀) (ord R x₀)).flatMap
        (fun p => (SCGen.opathsN ord m p.1 p.2 z).map (fun γ => p :: γ))) at hmem
      by_cases hxz : x₀ = z
      · rw [if_pos hxz] at hmem; simp at hmem
      · rw [if_neg hxz, List.mem_flatMap] at hmem
        obtain ⟨p, hp, hγ⟩ := hmem
        rw [List.mem_map] at hγ
        obtain ⟨γ, _, hcons⟩ := hγ
        injection hcons with hpq _
        subst hpq
        have hpk := SCGen.mem_kids hp
        have hordp := ((hord R x₀).2 p.2).1 hpk.2
        have hpp : p.2 ∈ p.1 := SCGen.kids_root_mem (fun u hu => by
          have hu' := ((hord R x₀).2 u).1 hu
          exact mem_erase.2 ⟨hu'.2.1, hu'.1⟩) (hord R x₀).1 hp
        refine ⟨hpk.1, hpp, ?_, ?_⟩
        · simpa using List.IsChain.cons_cons hordp.2.2 (List.isChain_singleton p.2)
        · simpa using sdiff_mem_kids_subset hord hp
  | cons a Γ₁' ih =>
    intro n R x₀ hmem
    cases n with
    | zero => simp [SCGen.opathsN] at hmem
    | succ m =>
      change a :: (Γ₁' ++ q :: Γ₂) ∈
        (if x₀ = z then [[]] else (SCGen.kids (R.erase x₀) (ord R x₀)).flatMap
          (fun p => (SCGen.opathsN ord m p.1 p.2 z).map (fun γ => p :: γ))) at hmem
      by_cases hxz : x₀ = z
      · rw [if_pos hxz] at hmem; simp at hmem
      · rw [if_neg hxz, List.mem_flatMap] at hmem
        obtain ⟨p, hp, hγ⟩ := hmem
        rw [List.mem_map] at hγ
        obtain ⟨γ, hγmem, hcons⟩ := hγ
        injection hcons with hpa hγeq
        subst hpa; subst hγeq
        have hpk := SCGen.mem_kids hp
        have hordp := ((hord R x₀).2 p.2).1 hpk.2
        obtain ⟨ih1, ih2, ih3, ih4⟩ := ih m p.1 p.2 hγmem
        have hlast : (x₀ :: (p :: Γ₁').map Prod.snd).getLast (by simp) =
            (p.2 :: Γ₁'.map Prod.snd).getLast (by simp) := by
          simp [List.getLast_cons]
        refine ⟨?_, ih2, ?_, ?_⟩
        · rw [hlast]
          exact ih1.trans (erase_subset_erase _ (hpk.1.trans (erase_subset x₀ R)))
        · simpa [List.map_cons] using List.IsChain.cons_cons hordp.2.2 ih3
        · intro y hy
          by_cases hyp : y ∈ p.1
          · have hy1 : y ∈ p.1 \ q.1 := mem_sdiff.2 ⟨hyp, (mem_sdiff.1 hy).2⟩
            have hy2 := ih4 hy1
            rw [mem_biUnion] at hy2 ⊢
            obtain ⟨v, hv, hyv⟩ := hy2
            refine ⟨v, ?_, hyv⟩
            simp only [List.map_cons, List.toFinset_cons, mem_insert] at hv ⊢
            exact Or.inr hv
          · have hy1 : y ∈ R \ p.1 := mem_sdiff.2 ⟨(mem_sdiff.1 hy).1, hyp⟩
            have hy2 := sdiff_mem_kids_subset hord hp hy1
            rw [mem_biUnion]
            refine ⟨x₀, ?_, hy2⟩
            simp

/-! ## §2. Path construction and Green-function exclusion bound -/

/-- A chain of length at least `2` in `restr G R` has all vertices in `R`. -/
private lemma mem_of_isChain_restr {R : Finset V} :
    ∀ {l : List V}, l.IsChain (restr G R).Adj → 2 ≤ l.length → ∀ v ∈ l, v ∈ R
  | [], _, hlen, _, _ => by simp at hlen
  | [_], _, hlen, _, _ => by simp at hlen
  | [a, b], hch, _, v, hv => by
    have hab : (restr G R).Adj a b := hch.rel
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hab.2.1
    · exact hab.2.2
  | a :: b :: c :: rest, hch, _, v, hv => by
    have hab : (restr G R).Adj a b := hch.rel
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact hab.2.1
    · exact mem_of_isChain_restr hch.of_cons (by simp) v hv'

/-- Build a `G.Path x y` from a duplicate-free `G`-chain starting at `x` and ending at `y`. -/
private def pathOfList {x y : V} (l : List V)
    (hhead : l.head? = some x) (hlast : l.getLast? = some y)
    (hnd : l.Nodup) (hchain : l.IsChain G.Adj) : G.Path x y :=
  have hne : l ≠ [] := fun h => by simp [h] at hhead
  have hx : l.head hne = x :=
    Option.some.inj (by rw [← List.head?_eq_some_head hne]; exact hhead)
  have hy : l.getLast hne = y :=
    Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne]; exact hlast)
  ⟨(SimpleGraph.Walk.ofSupport l hne hchain).copy hx hy,
    (SimpleGraph.Walk.isPath_def _).2 (by
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]; exact hnd)⟩

/-- Removing a vertex `u` deletes every simple path `π₀` passing through `u` from `greenFn`
(`paper/parts/pathpairs.tex:100`). -/
private lemma greenFn_restr_le_sub_path (d : ℕ) {R : Finset V} {u x y : V}
    (hu : u ∉ R) (hxy : x ≠ y) (π₀ : G.Path x y) (huπ : u ∈ π₀.1.support) :
    Walks.greenFn (restr G R) d x y ≤ Walks.greenFn G d x y - ((d : ℝ)⁻¹) ^ π₀.1.length := by
  set l₀ := π₀.1.support
  have hne₀ : l₀ ≠ [] := SimpleGraph.Walk.support_ne_nil π₀.1
  have hl₀_mem : l₀ ∈ Walks.pl G x y := by
    rw [Walks.mem_pl]
    refine ⟨?_, ?_, π₀.2.support_nodup, SimpleGraph.Walk.isChain_adj_support π₀.1⟩
    · rw [List.head?_eq_some_head hne₀, SimpleGraph.Walk.head_support]
    · rw [List.getLast?_eq_some_getLast hne₀, SimpleGraph.Walk.getLast_support]
  have hwd₀ : Walks.wd d l₀ = ((d : ℝ)⁻¹) ^ π₀.1.length := by
    unfold Walks.wd
    rw [SimpleGraph.Walk.length_support]
    simp
  have hsub : Walks.pl (restr G R) x y ⊆ (Walks.pl G x y).erase l₀ := by
    intro l hl
    rw [Walks.mem_pl] at hl
    obtain ⟨hh, hlast, hnd, hch⟩ := hl
    refine mem_erase.2 ⟨?_, Walks.mem_pl.2 ⟨hh, hlast, hnd, hch.imp fun _ _ h => h.1⟩⟩
    intro heq
    subst heq
    have hlen2 : 2 ≤ l₀.length := by
      cases h : l₀ with
      | nil => exact absurd h hne₀
      | cons a t =>
        cases t with
        | nil =>
          rw [h] at hh hlast
          simp only [List.head?_cons, Option.some.injEq] at hh
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact absurd (hh.symm.trans hlast) hxy
        | cons b t' => simp
    exact hu (mem_of_isChain_restr hch hlen2 u huπ)
  rw [Walks.greenFn_eq_pl, Walks.greenFn_eq_pl]
  calc ∑ l ∈ Walks.pl (restr G R) x y, Walks.wd d l
      ≤ ∑ l ∈ (Walks.pl G x y).erase l₀, Walks.wd d l :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Walks.wd_nonneg d _
    _ = (∑ l ∈ Walks.pl G x y, Walks.wd d l) - Walks.wd d l₀ := sum_erase_eq_sub hl₀_mem
    _ = (∑ l ∈ Walks.pl G x y, Walks.wd d l) - ((d : ℝ)⁻¹) ^ π₀.1.length := by rw [hwd₀]

/-- Along a regular prefix `p = pref ++ [x]` with `u = pref.getLast`, any deleted vertex
`y ∈ (R_0.erase u) \ q.1` has `greenFn (restr G R) d x y ≤ (S^A)⁻¹` whenever `u ∉ R` and `x`
satisfies the two (armtests) bounds of `ArmFarStmt` (`pathpairs.tex:96-101`). -/
private lemma greenFn_restr_le_of_regular {d A Rarm : ℕ} {S : ℕ}
    {pref : List V} (hpref : pref ≠ []) {x y : V}
    (hchain : (pref ++ [x]).IsChain G.Adj)
    (hreg : ArmRegular G (fun _ => True) Rarm (pref ++ [x]))
    (hfar : ∀ y' : V, (∀ w : G.Walk x y', Rarm - 2 ≤ w.length) →
      Walks.greenFn G d x y' ≤ ((S : ℝ) ^ A)⁻¹)
    (halt : ∀ (y' : V) (π₀ : G.Path x y'), π₀.1.length ≤ Rarm + 1 →
      Walks.greenFn G d x y' - ((d : ℝ)⁻¹) ^ π₀.1.length ≤ ((S : ℝ) ^ A)⁻¹)
    {R : Finset V} (huR : pref.getLast hpref ∉ R)
    (hyx : y ≠ x) (hyu : y ≠ pref.getLast hpref)
    (hydel : ∃ v ∈ pref, y = v ∨ G.Adj v y) :
    Walks.greenFn (restr G R) d x y ≤ ((S : ℝ) ^ A)⁻¹ := by
  set p := pref ++ [x]
  set k := pref.length - 1
  set u := pref.getLast hpref
  have hk_pos : 1 ≤ pref.length := List.length_pos_of_ne_nil hpref
  have hplen : p.length = k + 2 := by simp [p, k]; omega
  have hpk : p[k]'(by omega) = u := by
    have : p[k]'(by omega) = pref[k]'(by omega) := List.getElem_append_left (by omega)
    dsimp only [u]
    rw [this, List.getLast_eq_getElem]
  have hpx : p[k + 1]'(by omega) = x := by
    simp [p, k, List.getElem_append_right (by omega : pref.length ≤ k + 1)]
  by_cases hdist : ∀ w : G.Walk x y, Rarm - 2 ≤ w.length
  · exact (SCGreen.greenFn_mono_graph (restr_le G R) x y).trans (hfar y hdist)
  · push Not at hdist
    obtain ⟨w₀, hw₀⟩ := hdist
    -- Helper: for any `j ≤ k`, `(p.drop j).reverse` is a simple `G`-chain from `x` to `p[j]`
    -- passing through `u`.
    have hslice : ∀ (j : ℕ) (hj : j ≤ k),
        let s := (p.drop j).reverse
        s.head? = some x ∧ s.getLast? = some (p[j]'(by omega)) ∧ s.Nodup ∧
          s.IsChain G.Adj ∧ u ∈ s ∧ s.length = k + 2 - j := by
      intro j hj
      set s := (p.drop j).reverse
      have hhead : s.head? = some x := by
        simp only [s, List.head?_reverse]
        rw [show p.drop j = pref.drop j ++ [x] from List.drop_append_of_le_length (by omega)]
        simp
      have hlast : s.getLast? = some (p[j]'(by omega)) := by
        simp only [s, List.getLast?_reverse, List.head?_drop]
        exact List.getElem?_eq_getElem (by omega)
      have hnd : s.Nodup := List.nodup_reverse.2 (hreg.1.sublist (List.drop_sublist j p))
      have hch : s.IsChain G.Adj :=
        List.isChain_reverse.2 ((hchain.drop j).imp fun _ _ h => h.symm)
      have hu_mem : u ∈ s := by
        rw [List.mem_reverse, ← hpk]
        have hidx : k - j < (p.drop j).length := by simp [hplen]; omega
        have heq : (p.drop j)[k - j]'hidx = p[k]'(by omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← heq]
        exact List.getElem_mem hidx
      have hslen : s.length = k + 2 - j := by simp [s, hplen]
      exact ⟨hhead, hlast, hnd, hch, hu_mem, hslen⟩
    by_cases hypref : y ∈ pref
    · obtain ⟨j, hjlt, hjy⟩ := List.mem_iff_getElem.1 hypref
      have hpj : p[j]'(by omega) = y := by
        rw [List.getElem_append_left hjlt]; exact hjy
      have hjk : j < k := by
        have hne : j ≠ k := fun h => by subst h; exact hyu (hpj.symm.trans hpk)
        omega
      have hw_rev : (w₀.reverse.copy hpj.symm hpx.symm : G.Walk (p[j]'(by omega)) (p[k + 1]'(by omega))).length =
          w₀.length := by simp
      have hsep := hreg.2.2 j (k + 1) (by omega) (by omega) (by omega)
        (w₀.reverse.copy hpj.symm hpx.symm)
      rw [hw_rev] at hsep
      have hkj_le : k + 1 - j ≤ Rarm + 1 := by omega
      obtain ⟨hhead, hlast, hnd, hch, hu_mem, hslen⟩ := hslice j (by omega)
      rw [hpj] at hlast
      set π₀ := pathOfList (G := G) (p.drop j).reverse hhead hlast hnd hch
      have hπlen : π₀.1.length ≤ Rarm + 1 := by
        change ((SimpleGraph.Walk.ofSupport (p.drop j).reverse _ _).copy _ _).length ≤ Rarm + 1
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport, hslen]
        omega
      have huπ : u ∈ π₀.1.support := by
        change u ∈ ((SimpleGraph.Walk.ofSupport (p.drop j).reverse _ _).copy _ _).support
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
        exact hu_mem
      exact (greenFn_restr_le_sub_path (G := G) d huR hyx.symm π₀ huπ).trans (halt y π₀ hπlen)
    · obtain ⟨v, hvpref, hv⟩ := hydel
      have hvy : G.Adj v y := hv.resolve_left (fun h => hypref (h ▸ hvpref))
      obtain ⟨j, hjlt, hjv⟩ := List.mem_iff_getElem.1 hvpref
      have hpj : p[j]'(by omega) = v := by
        rw [List.getElem_append_left hjlt]; exact hjv
      have hjk : j ≤ k := by omega
      set w₁ : G.Walk (p[j]'(by omega)) (p[k + 1]'(by omega)) :=
        (SimpleGraph.Walk.cons hvy w₀.reverse).copy hpj.symm hpx.symm
      have hw₁_len : w₁.length = w₀.length + 1 := by simp [w₁]
      have hsep := hreg.2.2 j (k + 1) (by omega) (by omega) (by omega) w₁
      rw [hw₁_len] at hsep
      have hkj_le : k + 1 - j + 1 ≤ Rarm + 1 := by omega
      obtain ⟨hhead, hlast, hnd, hch, hu_mem, hslen⟩ := hslice j hjk
      set s := (p.drop j).reverse
      have hsne : s ≠ [] := fun h => by simp [h] at hhead
      set l₀ := s ++ [y]
      have hl₀_head : l₀.head? = some x := by
        rw [List.head?_append_of_ne_nil _ hsne]; exact hhead
      have hl₀_last : l₀.getLast? = some y := by simp [l₀]
      have hy_not_p : y ∉ p := by
        simp only [p, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hypref, hyx⟩
      have hy_not_s : y ∉ s := fun hy => hy_not_p (List.mem_of_mem_drop (List.mem_reverse.1 hy))
      have hl₀_nd : l₀.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton y, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.1 hb]
        exact fun h => hy_not_s (h ▸ ha)
      have hl₀_ch : l₀.IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton y, fun a ha b hb => ?_⟩
        rw [hlast, Option.mem_some_iff] at ha
        simp only [List.head?_singleton, Option.mem_some_iff] at hb
        subst ha; subst hb
        rw [hpj]
        exact hvy
      set π₀ := pathOfList (G := G) l₀ hl₀_head hl₀_last hl₀_nd hl₀_ch
      have hπlen : π₀.1.length ≤ Rarm + 1 := by
        change ((SimpleGraph.Walk.ofSupport l₀ _ _).copy _ _).length ≤ Rarm + 1
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
        simp only [l₀, List.length_append, List.length_singleton, hslen]
        omega
      have huπ : u ∈ π₀.1.support := by
        change u ∈ ((SimpleGraph.Walk.ofSupport l₀ _ _).copy _ _).support
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
        exact List.mem_append_left [y] hu_mem
      exact (greenFn_restr_le_sub_path (G := G) d huR hyx.symm π₀ huπ).trans (halt y π₀ hπlen)

/-! ## §3. Single-vertex deletion bound and Finset induction -/

/-- Vacancy lower bound `1 - p_R(y) ≥ 1 / (1 + λ)` for activities in `[0, λ]`. -/
private lemma one_sub_occf_ge {b' : V → ℝ} (hb0 : ∀ v, 0 ≤ b' v) {lam : ℝ}
    (hbl : ∀ v, b' v ≤ lam) {R : Finset V} {y : V} (hy : y ∈ R) :
    1 / (1 + lam) ≤ 1 - SCGen.occf G b' R y := by
  have hlam : 0 ≤ lam := (hb0 y).trans (hbl y)
  have hZ : 0 < SCGen.Zf G b' R := lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb0 R)
  have hZe : 0 < SCGen.Zf G b' (R.erase y) :=
    lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb0 (R.erase y))
  have hdel := SCGen.Zf_delete (G := G) b' hy
  have hsub : delN G R y ⊆ R.erase y := fun v hv => (mem_filter.1 hv).1
  have hmono : SCGen.Zf G b' (delN G R y) ≤ SCGen.Zf G b' (R.erase y) :=
    covpoint_Zf_mono G hb0 hsub
  have h1sub : 1 - SCGen.occf G b' R y = SCGen.Zf G b' (R.erase y) / SCGen.Zf G b' R := by
    rw [SCGen.occf_self b' hy, one_sub_div hZ.ne', hdel]
    ring
  rw [h1sub, div_le_div_iff₀ (by linarith) hZ]
  have hZdn0 : 0 ≤ SCGen.Zf G b' (delN G R y) :=
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb0 _)).le
  have hmul : b' y * SCGen.Zf G b' (delN G R y) ≤ lam * SCGen.Zf G b' (R.erase y) :=
    mul_le_mul (hbl y) hmono hZdn0 hlam
  nlinarith

/-- One-vertex deletion ratio bound: erasing `y ≠ x` from `R` increases `occf` at `x` by at most
`exp (Kd * |ncov G b' R x y|)` (`pathpairs.tex:101-103`). -/
private lemma occf_erase_le_exp {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b' : V → ℝ} (hb' : ∀ v, 0 ≤ b' v ∧ b' v ≤ lamc d) {R : Finset V} {x y : V}
    (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    SCGen.occf G b' (R.erase y) x ≤
      Real.exp (lamc d * (1 + lamc d) * ((1 + lamc d) ^ (d + 1) + lamc d) *
          |ncov G b' R x y|) *
        SCGen.occf G b' R x := by
  have hb0 : ∀ v, 0 ≤ b' v := fun v => (hb' v).1
  have hbl : ∀ v, b' v ≤ lamc d := fun v => (hb' v).2
  have hlam : 0 < lamc d := lamc_pos hd
  have hZ : ∀ R' ⊆ R, SCGen.Zf G b' R' ≠ 0 := fun R' _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb0 R')).ne'
  have hsub := SCGen.occf_sub_erase (G := G) b' hy x hZ
  have hcov := SCGen.covf_eq_one_step (G := G) b' hy x hZ
  have hprod : (1 - SCGen.occf G b' R y) *
      (SCGen.occf G b' (R.erase y) x - SCGen.occf G b' R x) =
      -(b' y * b' x * ncov G b' R x y) := by
    have h1 : (1 - SCGen.occf G b' R y) *
        (SCGen.occf G b' R x - SCGen.occf G b' (R.erase y) x) = SCGen.covf G b' R y x := by
      rw [hsub, hcov, SCGen.varf]; ring
    rw [SCGen.covf_eq_hcCov, ← SCClkRows.ncov_mul_eq_hcCov G hb0 hy hx hxy.symm,
      SCClkRows.ncov_symm G b' R y x] at h1
    linarith
  have hvac : 1 / (1 + lamc d) ≤ 1 - SCGen.occf G b' R y :=
    one_sub_occf_ge hb0 hbl hy
  have hvac_pos : 0 < 1 - SCGen.occf G b' R y := lt_of_lt_of_le (by positivity) hvac
  have hdiff_le : SCGen.occf G b' (R.erase y) x - SCGen.occf G b' R x ≤
      lamc d * (1 + lamc d) * b' x * |ncov G b' R x y| := by
    have hneg : -(b' y * b' x * ncov G b' R x y) ≤ b' y * b' x * |ncov G b' R x y| := by
      have hle := neg_le_abs (ncov G b' R x y)
      have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (hb0 y) (hb0 x))
      linarith
    have hby : b' y * b' x * |ncov G b' R x y| ≤ lamc d * b' x * |ncov G b' R x y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbl y) (hb0 x)) (abs_nonneg _)
    have h1 : (1 - SCGen.occf G b' R y) *
        (SCGen.occf G b' (R.erase y) x - SCGen.occf G b' R x) ≤
        lamc d * b' x * |ncov G b' R x y| := by linarith
    rw [← le_div_iff₀' hvac_pos] at h1
    have hinv : (1 - SCGen.occf G b' R y)⁻¹ ≤ 1 + lamc d := by
      rw [one_div] at hvac
      exact (inv_le_comm₀ hvac_pos (by linarith)).2 hvac
    calc SCGen.occf G b' (R.erase y) x - SCGen.occf G b' R x
        ≤ lamc d * b' x * |ncov G b' R x y| * (1 - SCGen.occf G b' R y)⁻¹ := by
          rwa [div_eq_mul_inv] at h1
      _ ≤ lamc d * b' x * |ncov G b' R x y| * (1 + lamc d) :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg hlam.le (hb0 x)) (abs_nonneg _))
      _ = lamc d * (1 + lamc d) * b' x * |ncov G b' R x y| := by ring
  have hbx_le : b' x ≤ ((1 + lamc d) ^ (d + 1) + lamc d) * SCGen.occf G b' R x := by
    have hlow := rd_occ_lower G hdeg hb0 hbl hx
    rw [← SCGen.occf_eq_hcOcc] at hlow
    have hden : 0 < (1 + lamc d) ^ (d + 1) + lamc d := by positivity
    rwa [div_le_iff₀' hden] at hlow
  have hocc_nn : 0 ≤ SCGen.occf G b' R x := (covpoint_occf_mem G hb0 R x).1
  set Kd := lamc d * (1 + lamc d) * ((1 + lamc d) ^ (d + 1) + lamc d)
  have hstep : SCGen.occf G b' (R.erase y) x ≤
      (1 + Kd * |ncov G b' R x y|) * SCGen.occf G b' R x := by
    have hmul : lamc d * (1 + lamc d) * b' x * |ncov G b' R x y| ≤
        Kd * |ncov G b' R x y| * SCGen.occf G b' R x := by
      have := mul_le_mul_of_nonneg_left hbx_le (by positivity : 0 ≤ lamc d * (1 + lamc d))
      have := mul_le_mul_of_nonneg_right this (abs_nonneg (ncov G b' R x y))
      linarith
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (Kd * |ncov G b' R x y|)]) hocc_nn)

/-- Deleting a disjoint finset `F` from `Q ∪ F` increases `occf` at `x ∈ Q` by at most
`exp (|F| * Kd * δ)` when every intermediate normalized covariance is bounded by `δ`. -/
private lemma occf_union_sdiff_le_exp {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b' : V → ℝ} (hb' : ∀ v, 0 ≤ b' v ∧ b' v ≤ lamc d) {Q : Finset V} {x : V} (hx : x ∈ Q)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ F : Finset V, Disjoint Q F →
      (∀ R, Q ⊆ R → R ⊆ Q ∪ F → ∀ y ∈ F, |ncov G b' R x y| ≤ δ) →
      SCGen.occf G b' Q x ≤
        Real.exp ((F.card : ℝ) *
          (lamc d * (1 + lamc d) * ((1 + lamc d) ^ (d + 1) + lamc d) * δ)) *
          SCGen.occf G b' (Q ∪ F) x := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert y F' hy ih =>
    intro hdisj hbound
    set Kd := lamc d * (1 + lamc d) * ((1 + lamc d) ^ (d + 1) + lamc d)
    have hlam : 0 < lamc d := lamc_pos hd
    have hKd : 0 ≤ Kd := by positivity
    have hyQ : y ∉ Q := Finset.disjoint_right.1 hdisj (mem_insert_self y F')
    have hdisj' : Disjoint Q F' :=
      hdisj.mono_right (subset_insert y F')
    have hbound' : ∀ R, Q ⊆ R → R ⊆ Q ∪ F' → ∀ z ∈ F', |ncov G b' R x z| ≤ δ :=
      fun R hQR hR z hz => hbound R hQR (hR.trans (union_subset_union_right (subset_insert y F')))
        z (mem_insert_of_mem hz)
    have hih := ih hdisj' hbound'
    set R := Q ∪ insert y F'
    have hRerase : R.erase y = Q ∪ F' := by
      ext z
      simp only [R, mem_erase, mem_union, mem_insert]
      constructor
      · rintro ⟨hzy, hzQ | rfl | hzF'⟩
        · exact Or.inl hzQ
        · exact absurd rfl hzy
        · exact Or.inr hzF'
      · rintro (hzQ | hzF')
        · exact ⟨fun h => hyQ (h ▸ hzQ), Or.inl hzQ⟩
        · exact ⟨fun h => hy (h ▸ hzF'), Or.inr (Or.inr hzF')⟩
    have hxR : x ∈ R := mem_union_left _ hx
    have hyR : y ∈ R := mem_union_right _ (mem_insert_self y F')
    have hxy : x ≠ y := fun h => hyQ (h ▸ hx)
    have hstep := occf_erase_le_exp hd hdeg hb' hxR hyR hxy
    rw [hRerase] at hstep
    have hnc : |ncov G b' R x y| ≤ δ :=
      hbound R subset_union_left subset_rfl y (mem_insert_self y F')
    have hexp_le : Real.exp (Kd * |ncov G b' R x y|) ≤ Real.exp (Kd * δ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnc hKd)
    have hoccR : 0 ≤ SCGen.occf G b' R x := (covpoint_occf_mem G (fun v => (hb' v).1) R x).1
    have hstep' : SCGen.occf G b' (Q ∪ F') x ≤ Real.exp (Kd * δ) * SCGen.occf G b' R x :=
      hstep.trans (mul_le_mul_of_nonneg_right hexp_le hoccR)
    calc SCGen.occf G b' Q x
        ≤ Real.exp ((F'.card : ℝ) * (Kd * δ)) * SCGen.occf G b' (Q ∪ F') x := hih
      _ ≤ Real.exp ((F'.card : ℝ) * (Kd * δ)) * (Real.exp (Kd * δ) * SCGen.occf G b' R x) :=
          mul_le_mul_of_nonneg_left hstep' (Real.exp_pos _).le
      _ = Real.exp (((insert y F').card : ℝ) * (Kd * δ)) * SCGen.occf G b' R x := by
          rw [← mul_assoc, ← Real.exp_add, card_insert_of_notMem hy]
          push_cast; ring_nf

end aux

/-! ## §4. Proof of `arm_remove` -/

/-- **[ARM-REMOVE]** (pathpairs.tex Lemma `armremove`; clocks.md §7 third paragraph). Type verbatim
the frozen `N.arm_remove` (`SCClkSibMajNodes.lean:65`). -/
theorem arm_remove_proof {d : ℕ} (hd : 2 ≤ d) (H_far : ArmFarStmt d) : ArmRemoveStmt d := by
  obtain ⟨β, Ccov, hβ_half, hβ_le, hCcov_nn, hcov⟩ := SCClkRows.covpoint hd
  have hlam : 0 < lamc d := lamc_pos hd
  set Kd : ℝ := lamc d * (1 + lamc d) * ((1 + lamc d) ^ (d + 1) + lamc d)
  set C₂ : ℝ := ((d : ℝ) + 2) * (Kd * Ccov)
  have hKd_nn : 0 ≤ Kd := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  obtain ⟨C₁₀, hC₁₀⟩ := H_far 4
  refine ⟨C₂, hC₂_nn, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, hD₀⟩ := hC₁₀ C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, hD'₀⟩ := hD₀ D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  intro V _ _ G _ hdeg T b hSib hbpos i S hS κ hκT hκb hτ0 hτ1 hord x₀ z Γ₁ q Γ₂ hΓ hlen hreg
  set b' := bDisc b κ.τ
  set pref := x₀ :: Γ₁.map Prod.snd
  have hpref_ne : pref ≠ [] := by simp [pref]
  set u := pref.getLast hpref_ne
  set x := q.2
  have hb' : ∀ v, 0 ≤ b' v ∧ b' v ≤ lamc d := fun v => by
    have hbv := hSib.1 v
    have hexp_pos : 0 < Real.exp (-κ.τ) := Real.exp_pos _
    have hexp_le : Real.exp (-κ.τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    refine ⟨mul_nonneg hbv.1 hexp_pos.le, ?_⟩
    exact (mul_le_of_le_one_right hbv.1 hexp_le).trans hbv.2
  have hp_eq : x₀ :: (Γ₁ ++ [q]).map Prod.snd = pref ++ [x] := by
    simp [pref, x, List.map_append]
  obtain ⟨hq1_sub, hx_mem, hchain, hsdiff⟩ :=
    opathsN_split_props hord z q Γ₂ Γ₁ (κ.T.card + 1) κ.T x₀ hΓ
  rw [hp_eq] at hchain hreg
  have hx_pass : bFail G d (2 * S ^ D) x ≤ ((S : ℝ) ^ D')⁻¹ :=
    (hreg.2.1 x (by simp)).1
  obtain ⟨hfar, halt⟩ := hD'₀ D' hD' S hS V G hdeg x hx_pass
  set F := (κ.T.erase u) \ q.1
  have hdisj : Disjoint q.1 F := disjoint_sdiff_self_right
  have hunion : q.1 ∪ F = κ.T.erase u := union_sdiff_of_subset hq1_sub
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  have hrpow : (((S : ℝ) ^ (4 : ℕ))⁻¹) ^ β ≤ 1 / (S : ℝ) ^ 2 := by
    rw [Real.inv_rpow (by positivity), one_div]
    have hpow_ge : (S : ℝ) ^ (2 : ℕ) ≤ ((S : ℝ) ^ (4 : ℕ)) ^ β := by
      rw [← Real.rpow_natCast (S : ℝ) 2, ← Real.rpow_natCast (S : ℝ) 4,
        ← Real.rpow_mul hSpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num; linarith)
    exact inv_anti₀ (by positivity) hpow_ge
  have hreg_triv : ArmRegular G (fun _ => True) (armR C₁ S) (pref ++ [x]) :=
    ⟨hreg.1, fun _ _ => trivial, hreg.2.2⟩
  have hnc_bound : ∀ R, q.1 ⊆ R → R ⊆ q.1 ∪ F → ∀ y ∈ F,
      |ncov G b' R x y| ≤ Ccov / (S : ℝ) ^ 2 := by
    intro R _ hR y hyF
    rw [hunion] at hR
    have huR : u ∉ R := fun hu => (mem_erase.1 (hR hu)).1 rfl
    have hy_erase : y ∈ κ.T.erase u := (mem_sdiff.1 hyF).1
    have hy_not_q1 : y ∉ q.1 := (mem_sdiff.1 hyF).2
    have hyu : y ≠ u := (mem_erase.1 hy_erase).1
    have hyx : y ≠ x := fun h => hy_not_q1 (h ▸ hx_mem)
    have hy_del : ∃ v ∈ pref, y = v ∨ G.Adj v y := by
      have hy1 : y ∈ κ.T \ q.1 := mem_sdiff.2 ⟨mem_of_mem_erase hy_erase, hy_not_q1⟩
      have hy2 := hsdiff hy1
      rw [mem_biUnion] at hy2
      obtain ⟨v, hv, hyv⟩ := hy2
      refine ⟨v, List.mem_toFinset.1 hv, ?_⟩
      rcases mem_insert.1 hyv with rfl | hvn
      · exact Or.inl rfl
      · exact Or.inr ((G.mem_neighborFinset v y).1 hvn)
    have hgr : Walks.greenFn (restr G R) d x y ≤ ((S : ℝ) ^ (4 : ℕ))⁻¹ :=
      greenFn_restr_le_of_regular hpref_ne hchain hreg_triv hfar halt huR hyx hyu hy_del
    have hgr0 : 0 ≤ Walks.greenFn (restr G R) d x y := by
      rw [Walks.greenFn_eq_pl]
      exact sum_nonneg fun _ _ => Walks.wd_nonneg d _
    have hpt := (hcov V G hdeg b' hb' R).1 x y
    calc |ncov G b' R x y|
        ≤ Ccov * min 1 (Walks.greenFn (restr G R) d x y ^ β) := hpt
      _ ≤ Ccov * Walks.greenFn (restr G R) d x y ^ β :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCcov_nn
      _ ≤ Ccov * (((S : ℝ) ^ (4 : ℕ))⁻¹) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgr0 hgr (by linarith)) hCcov_nn
      _ ≤ Ccov * (1 / (S : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hrpow hCcov_nn
      _ = Ccov / (S : ℝ) ^ 2 := by ring
  have hmain := occf_union_sdiff_le_exp hd hdeg hb' hx_mem (Ccov / (S : ℝ) ^ 2)
    (by positivity) F hdisj hnc_bound
  rw [hunion] at hmain
  have hFcard : F.card ≤ (d + 2) * S := by
    have hFsub : F ⊆ pref.toFinset.biUnion (fun v => insert v (G.neighborFinset v)) :=
      (sdiff_subset_sdiff (erase_subset u κ.T) subset_rfl).trans hsdiff
    calc F.card
        ≤ (pref.toFinset.biUnion (fun v => insert v (G.neighborFinset v))).card :=
          card_le_card hFsub
      _ ≤ ∑ v ∈ pref.toFinset, (insert v (G.neighborFinset v)).card := card_biUnion_le
      _ ≤ ∑ _v ∈ pref.toFinset, (d + 2) := sum_le_sum fun v _ => by
          have := card_insert_le v (G.neighborFinset v)
          rw [card_neighborFinset_eq_degree] at this
          have := hdeg v
          omega
      _ = pref.toFinset.card * (d + 2) := by simp
      _ ≤ pref.length * (d + 2) := Nat.mul_le_mul_right _ (List.toFinset_card_le pref)
      _ ≤ S * (d + 2) := Nat.mul_le_mul_right _ (by simp [pref]; omega)
      _ = (d + 2) * S := Nat.mul_comm _ _
  have hexp_bound : (F.card : ℝ) * (Kd * (Ccov / (S : ℝ) ^ 2)) ≤ C₂ / (S : ℝ) := by
    have hFc : (F.card : ℝ) ≤ ((d : ℝ) + 2) * (S : ℝ) := by exact_mod_cast hFcard
    calc (F.card : ℝ) * (Kd * (Ccov / (S : ℝ) ^ 2))
        ≤ (((d : ℝ) + 2) * (S : ℝ)) * (Kd * (Ccov / (S : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hFc (by positivity)
      _ = C₂ / (S : ℝ) := by
          dsimp only [C₂]
          field_simp [hSpos.ne']
  have hocc_nn : 0 ≤ SCGen.occf G b' (κ.T.erase u) x :=
    (covpoint_occf_mem G (fun v => (hb' v).1) _ x).1
  exact hmain.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp_bound) hocc_nn)

end N
end SM
end SCClkSib
end CritFPTAS
