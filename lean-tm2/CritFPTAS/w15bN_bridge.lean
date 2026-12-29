import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15 (T2), node BRIDGE: proof of `BridgeStmt` (round w15b)

Template: `bridge_node` in `WalksT2Sub.lean` (statement `BridgeStmt d`, `WalksT2Stmts.lean`).
Source: `proof/walks.md` line 304 ("after an allowed step one may continue the path with all
earlier restrictions dropped. The actual continuation is a prefix of this fresh path") and line 306
("let `Q` be the resulting suffix starting at `X_{t+1}` with its incoming dart, killed also on
reaching `S`"). Design report: `reports/WALKS15-design.md` §8 (node 4).

## Proof

Fix a live prefix `τ` from `a`, a fresh step `u`, `S = V(τ)`, `H = exG G S` and the tail
`p = head τ ∈ S`.

**(a), exact identity.** `l ↦ l.take (|l| - |τ|)` is a bijection from the suffix class
`sufCls G a (u :: τ)` onto the dart displays `dartSet H u p`, with inverse `l' ↦ l' ++ τ`
(`Finset.sum_nbij'`). Every vertex of an `H`-display from `u ∉ S` lies outside `S`
(`w15bBridge_avoid`), so the dart filter is automatic (`w15bBridge_ex_dart`),
`freshNbrs G (l' ++ τ) = dartFresh H p l'` (`w15bBridge_fresh_eq`; the `erase p` is a no-op since
`p ∈ S` is isolated in `H`), and `liveWt (m ++ τ) = liveWt (u :: τ) · dartWt m` for `m ≠ []`
(`w15bBridge_liveWt_append`). Hence `disp G (l' ++ τ) = liveWt (u :: τ) · dartDisp H p l'`
(`w15bBridge_disp_eq`).

**(b), monotone coupling.** For any subgraph `H ≤ G` and any `G`-neighbour `p` of `x`,
`dartStopE H x p Φ ≤ dartStopE G x p (supPref Φ)` (`w15bBridge_couple`, at the root class). Proof
by induction on dart classes (`w15bBridge_split`, the dart analogue of `sufCls_split`):
`dartDisp_H σ = dartDisp_G σ + Σ_{w ∈ dartFresh_G σ \ dartFresh_H σ} dartWt (w :: σ)` and
`dartWt (w :: σ) Φ σ = Σ_{l ⊒ w :: σ} dartDisp_G l · Φ σ ≤ Σ_{l ⊒ w :: σ} dartDisp_G l · supPref Φ l`
(`w15bBridge_mass`, the dart analogue of `sum_disp_ext`; `le_supPref`, `supPref_mono`;
`dartDisp_G ≥ 0` from `dartDisp_eq` and `disp_nonneg`). (b) is (a) applied to
`Φ ∘ take (|l| - |τ|)` followed by the coupling with `H = exG G V(τ)`.

The hypothesis `∀ l, 0 ≤ Φ l` of (b) is not needed by this proof (it is part of the frozen type).

## Reused (exact names)

`dartSet`, `dartFresh`, `dartDisp`, `dartWt`, `dartStopE`, `dartDisp_eq`, `disp_nonneg`, `disp`,
`liveWt`, `liveWt_nonneg`, `liveSet`, `mem_liveSet`, `IsLive`, `sufCls`, `mem_sufCls`,
`freshNbrs`, `live_cons_fresh`, `live_ne_nil`, `exists_fresh_of_suffix`, `suffix_cons_inj`,
`suffix_start`, `supPref`, `le_supPref`, `supPref_mono`, `exG`; the proof patterns of
`sufCls_split` and `sum_disp_ext` (adapted to dart classes). Mathlib/core: `Finset.sum_nbij'`,
`Finset.sum_sdiff`, `Finset.sum_biUnion`, `List.take_left'`, `List.isChain_append`,
`List.IsChain.infix`, `List.IsChain.imp_of_mem_imp`, `List.nodup_append`,
`List.getLast?_eq_some_iff`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Dart classes -/

/-- The dart class of `σ`: the dart displays from `x` (incoming tail `p`) extending `σ`. -/
noncomputable def w15bBridge_dCls (X : SimpleGraph V) [DecidableRel X.Adj] (x p : V)
    (σ : List V) : Finset (List V) :=
  (dartSet X x p).filter (fun l => σ <:+ l)

lemma w15bBridge_mem_dCls {X : SimpleGraph V} [DecidableRel X.Adj] {x p : V} {σ l : List V} :
    l ∈ w15bBridge_dCls X x p σ ↔ l ∈ dartSet X x p ∧ σ <:+ l := by
  unfold w15bBridge_dCls; rw [Finset.mem_filter]

lemma w15bBridge_mem_dartSet {X : SimpleGraph V} [DecidableRel X.Adj] {x p : V} {l : List V} :
    l ∈ dartSet X x p ↔ IsLive X x l ∧ l.reverse[1]? ≠ some p := by
  unfold dartSet; rw [Finset.mem_filter, mem_liveSet]

/-- The second vertex of a display is read off any suffix with at least two vertices. -/
lemma w15bBridge_rev1 {W : Type*} {τ l : List W} (hs : τ <:+ l) (h2 : 2 ≤ τ.length) :
    l.reverse[1]? = τ.reverse[1]? := by
  obtain ⟨e, rfl⟩ := hs
  rw [List.reverse_append, List.getElem?_append_left (by simp; omega)]

lemma w15bBridge_fresh_of_dartFresh {X : SimpleGraph V} [DecidableRel X.Adj] {p w : V}
    {σ : List V} (hw : w ∈ dartFresh X p σ) : w ∈ freshNbrs X σ := by
  unfold dartFresh at hw
  split_ifs at hw
  · exact Finset.mem_of_mem_erase hw
  · exact hw

/-- A dart display extended by an admissible continuation is a dart display. -/
lemma w15bBridge_cons_mem {X : SimpleGraph V} [DecidableRel X.Adj] {x p : V} {σ : List V}
    (hσ : σ ∈ dartSet X x p) {w : V} (hw : w ∈ dartFresh X p σ) : w :: σ ∈ dartSet X x p := by
  rw [w15bBridge_mem_dartSet] at hσ ⊢
  refine ⟨live_cons_fresh hσ.1 (w15bBridge_fresh_of_dartFresh hw), ?_⟩
  by_cases h1 : σ.length = 1
  · have hwp : w ≠ p := by
      unfold dartFresh at hw; rw [if_pos h1] at hw; exact Finset.ne_of_mem_erase hw
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 h1
    simpa using hwp
  · have h2 : 2 ≤ σ.length := by
      have := List.length_pos_iff.2 (live_ne_nil hσ.1); omega
    rw [w15bBridge_rev1 (List.suffix_cons w σ) h2]; exact hσ.2

/-- **Splitting a dart class** (dart analogue of `sufCls_split`). -/
lemma w15bBridge_split {X : SimpleGraph V} [DecidableRel X.Adj] {x p : V} {σ : List V}
    (hσ : σ ∈ dartSet X x p) (F : List V → ℝ) :
    ∑ l ∈ w15bBridge_dCls X x p σ, F l =
      F σ + ∑ w ∈ dartFresh X p σ, ∑ l ∈ w15bBridge_dCls X x p (w :: σ), F l := by
  have hσl := (w15bBridge_mem_dartSet.1 hσ).1
  have hset : w15bBridge_dCls X x p σ =
      insert σ ((dartFresh X p σ).biUnion (fun w => w15bBridge_dCls X x p (w :: σ))) := by
    ext l
    simp only [Finset.mem_insert, Finset.mem_biUnion, w15bBridge_mem_dCls]
    constructor
    · rintro ⟨hl, hs⟩
      by_cases he : l = σ
      · exact Or.inl he
      · have hll := w15bBridge_mem_dartSet.1 hl
        obtain ⟨w, hw, hsw⟩ := exists_fresh_of_suffix hσl hll.1 hs he
        refine Or.inr ⟨w, ?_, hl, hsw⟩
        unfold dartFresh
        split_ifs with h1
        · refine Finset.mem_erase.2 ⟨fun hwp => ?_, hw⟩
          obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 h1
          exact hll.2 (by rw [w15bBridge_rev1 hsw (by simp)]; simp [hwp])
        · exact hw
    · rintro (rfl | ⟨w, _, hl, hsw⟩)
      · exact ⟨hσ, List.suffix_refl _⟩
      · exact ⟨hl, (List.suffix_cons w σ).trans hsw⟩
  have hnotin : σ ∉ (dartFresh X p σ).biUnion (fun w => w15bBridge_dCls X x p (w :: σ)) := by
    simp only [Finset.mem_biUnion, w15bBridge_mem_dCls, not_exists, not_and]
    intro w _ _ hs
    have := hs.length_le; simp at this
  have hdisj : Set.PairwiseDisjoint (dartFresh X p σ : Set V)
      (fun w => w15bBridge_dCls X x p (w :: σ)) := by
    intro w _ w' _ hww'
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    exact hww' (suffix_cons_inj (w15bBridge_mem_dCls.1 hl).2 (w15bBridge_mem_dCls.1 hl').2)
  rw [hset, Finset.sum_insert hnotin, Finset.sum_biUnion hdisj]

/-- **Mass of a dart class** (dart analogue of `sum_disp_ext`):
`Σ_{l ⊒ σ} Pr(stopped dart display = l) = dartWt σ`. -/
lemma w15bBridge_mass {X : SimpleGraph V} [DecidableRel X.Adj] (d : ℕ) {x p : V} :
    ∀ σ ∈ dartSet X x p, ∑ l ∈ w15bBridge_dCls X x p σ, dartDisp X d p l = dartWt d σ := by
  suffices H : ∀ k, ∀ σ ∈ dartSet X x p, Fintype.card V + 1 - σ.length = k →
      ∑ l ∈ w15bBridge_dCls X x p σ, dartDisp X d p l = dartWt d σ from
    fun σ hσ => H _ σ hσ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro σ hσ hk
    rw [w15bBridge_split hσ]
    have hrec : ∀ w ∈ dartFresh X p σ,
        ∑ l ∈ w15bBridge_dCls X x p (w :: σ), dartDisp X d p l = dartWt d (w :: σ) := by
      intro w hw
      have hw' := w15bBridge_cons_mem hσ hw
      have hlen : (w :: σ).length ≤ Fintype.card V :=
        (w15bBridge_mem_dartSet.1 hw').1.2.1.length_le_card
      exact ih _ (by simp only [List.length_cons] at hlen ⊢; omega) (w :: σ) hw' rfl
    rw [Finset.sum_congr rfl hrec, dartDisp]; ring

/-- The class of the start is the whole dart display set. -/
lemma w15bBridge_dCls_start (X : SimpleGraph V) [DecidableRel X.Adj] (x p : V) :
    w15bBridge_dCls X x p [x] = dartSet X x p :=
  Finset.filter_true_of_mem fun _ hl => suffix_start (w15bBridge_mem_dartSet.1 hl).1

lemma w15bBridge_dartDisp_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x p : V} (hxp : G.Adj x p) {l : List V}
    (hl : l ∈ dartSet G x p) : 0 ≤ dartDisp G d p l := by
  rw [dartDisp_eq hd hxp hl]
  exact mul_nonneg (by positivity) (disp_nonneg x hd hdeg (Finset.mem_filter.1 hl).1)

/-! ### Subgraphs -/

section sub

variable {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]

lemma w15bBridge_dartSet_mono (hHG : ∀ x y, H.Adj x y → G.Adj x y) {x p : V} :
    dartSet H x p ⊆ dartSet G x p := by
  intro l hl
  rw [w15bBridge_mem_dartSet] at hl ⊢
  exact ⟨⟨hl.1.1, hl.1.2.1, List.IsChain.imp hHG hl.1.2.2⟩, hl.2⟩

lemma w15bBridge_fresh_mono (hHG : ∀ x y, H.Adj x y → G.Adj x y) :
    ∀ σ : List V, freshNbrs H σ ⊆ freshNbrs G σ
  | [] => by simp [freshNbrs]
  | v :: l => by
    intro w hw
    simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
    exact ⟨hHG _ _ hw.1, hw.2⟩

lemma w15bBridge_dartFresh_mono (hHG : ∀ x y, H.Adj x y → G.Adj x y) (p : V) (σ : List V) :
    dartFresh H p σ ⊆ dartFresh G p σ := by
  unfold dartFresh
  split_ifs
  · exact Finset.erase_subset_erase p (w15bBridge_fresh_mono hHG σ)
  · exact w15bBridge_fresh_mono hHG σ

/-- **Monotone coupling** (walks.md line 304, "The actual continuation is a prefix of this fresh
path"): for a subgraph `H` of `G` and a `G`-neighbour `p` of `x`, on every dart class of `H`,
`Σ_{l ⊒ σ in H} Pr_H(l) Φ(l) ≤ Σ_{l ⊒ σ in G} Pr_G(l) sup_{prefixes} Φ(l)`. -/
theorem w15bBridge_couple (hHG : ∀ x y, H.Adj x y → G.Adj x y) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x p : V} (hxp : G.Adj x p) (Φ : List V → ℝ) :
    ∀ σ ∈ dartSet H x p,
      ∑ l ∈ w15bBridge_dCls H x p σ, dartDisp H d p l * Φ l ≤
        ∑ l ∈ w15bBridge_dCls G x p σ, dartDisp G d p l * supPref Φ l := by
  suffices Hk : ∀ k, ∀ σ ∈ dartSet H x p, Fintype.card V + 1 - σ.length = k →
      ∑ l ∈ w15bBridge_dCls H x p σ, dartDisp H d p l * Φ l ≤
        ∑ l ∈ w15bBridge_dCls G x p σ, dartDisp G d p l * supPref Φ l from
    fun σ hσ => Hk _ σ hσ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro σ hσ hk
    have hσG : σ ∈ dartSet G x p := w15bBridge_dartSet_mono hHG hσ
    have hne : σ ≠ [] := live_ne_nil (w15bBridge_mem_dartSet.1 hσ).1
    have hsub : dartFresh H p σ ⊆ dartFresh G p σ := w15bBridge_dartFresh_mono hHG p σ
    have hA := w15bBridge_split hσ (fun l => dartDisp H d p l * Φ l)
    have hB := w15bBridge_split hσG (fun l => dartDisp G d p l * supPref Φ l)
    have hIH : ∀ w ∈ dartFresh H p σ,
        ∑ l ∈ w15bBridge_dCls H x p (w :: σ), dartDisp H d p l * Φ l ≤
          ∑ l ∈ w15bBridge_dCls G x p (w :: σ), dartDisp G d p l * supPref Φ l := by
      intro w hw
      have hw' := w15bBridge_cons_mem hσ hw
      have hlen : (w :: σ).length ≤ Fintype.card V :=
        (w15bBridge_mem_dartSet.1 hw').1.2.1.length_le_card
      exact ih _ (by simp only [List.length_cons] at hlen ⊢; omega) (w :: σ) hw' rfl
    have hΦσ : Φ σ ≤ supPref Φ σ := by
      obtain ⟨y, σ', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact le_supPref Φ y σ'
    have hlow : ∀ w ∈ dartFresh G p σ, dartWt d (w :: σ) * Φ σ ≤
        ∑ l ∈ w15bBridge_dCls G x p (w :: σ), dartDisp G d p l * supPref Φ l := by
      intro w hw
      have hw' := w15bBridge_cons_mem hσG hw
      rw [← w15bBridge_mass d (w :: σ) hw', Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' := w15bBridge_mem_dCls.1 hl
      refine mul_le_mul_of_nonneg_left ?_ (w15bBridge_dartDisp_nonneg hd hdeg hxp hl'.1)
      exact hΦσ.trans (supPref_mono Φ ((List.suffix_cons w σ).trans hl'.2))
    have hdG0 := w15bBridge_dartDisp_nonneg hd hdeg hxp hσG
    have hsd1 : ∑ w ∈ dartFresh G p σ \ dartFresh H p σ, dartWt d (w :: σ) +
        ∑ w ∈ dartFresh H p σ, dartWt d (w :: σ) = ∑ w ∈ dartFresh G p σ, dartWt d (w :: σ) :=
      Finset.sum_sdiff hsub
    have hsd2 : ∑ w ∈ dartFresh G p σ \ dartFresh H p σ,
          ∑ l ∈ w15bBridge_dCls G x p (w :: σ), dartDisp G d p l * supPref Φ l +
        ∑ w ∈ dartFresh H p σ,
          ∑ l ∈ w15bBridge_dCls G x p (w :: σ), dartDisp G d p l * supPref Φ l =
        ∑ w ∈ dartFresh G p σ,
          ∑ l ∈ w15bBridge_dCls G x p (w :: σ), dartDisp G d p l * supPref Φ l :=
      Finset.sum_sdiff hsub
    have hdH : dartDisp H d p σ = dartWt d σ - ∑ w ∈ dartFresh H p σ, dartWt d (w :: σ) := rfl
    have hdG : dartDisp G d p σ = dartWt d σ - ∑ w ∈ dartFresh G p σ, dartWt d (w :: σ) := rfl
    have hkey : dartDisp H d p σ * Φ σ = dartDisp G d p σ * Φ σ +
        (∑ w ∈ dartFresh G p σ \ dartFresh H p σ, dartWt d (w :: σ)) * Φ σ := by
      rw [hdH, hdG, ← hsd1]; ring
    have h1 : ∑ w ∈ dartFresh H p σ,
          ∑ l ∈ w15bBridge_dCls H x p (w :: σ), dartDisp H d p l * Φ l ≤
        ∑ w ∈ dartFresh H p σ,
          ∑ l ∈ w15bBridge_dCls G x p (w :: σ), dartDisp G d p l * supPref Φ l :=
      Finset.sum_le_sum hIH
    have h2 : (∑ w ∈ dartFresh G p σ \ dartFresh H p σ, dartWt d (w :: σ)) * Φ σ ≤
        ∑ w ∈ dartFresh G p σ \ dartFresh H p σ,
          ∑ l ∈ w15bBridge_dCls G x p (w :: σ), dartDisp G d p l * supPref Φ l := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun w hw => hlow w (Finset.mem_sdiff.1 hw).1
    have h3 : dartDisp G d p σ * Φ σ ≤ dartDisp G d p σ * supPref Φ σ :=
      mul_le_mul_of_nonneg_left hΦσ hdG0
    rw [hA, hB]
    linarith

/-- **Monotone coupling at the start**: `dartStopE H x p Φ ≤ dartStopE G x p (supPref Φ)`. -/
theorem w15bBridge_stop_le (hHG : ∀ x y, H.Adj x y → G.Adj x y) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x p : V} (hxp : G.Adj x p) (Φ : List V → ℝ) :
    dartStopE H d x p Φ ≤ dartStopE G d x p (supPref Φ) := by
  have hx : [x] ∈ dartSet H x p := by
    rw [w15bBridge_mem_dartSet]
    exact ⟨⟨rfl, List.nodup_singleton x, List.isChain_singleton x⟩, by simp⟩
  have h := w15bBridge_couple hHG hd hdeg hxp Φ [x] hx
  rw [w15bBridge_dCls_start, w15bBridge_dCls_start] at h
  exact h

end sub

/-! ### The exterior graph `G − V(τ)` -/

section exterior

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma w15bBridge_exG_adj {S : Finset V} {x y : V} :
    (exG G S).Adj x y ↔ G.Adj x y ∧ x ∉ S ∧ y ∉ S := Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every vertex of an `exG G S`-chain ending at `u ∉ S` lies outside `S`. -/
lemma w15bBridge_avoid {S : Finset V} {u : V} (hu : u ∉ S) :
    ∀ l : List V, l.getLast? = some u → l.IsChain (exG G S).Adj → ∀ z ∈ l, z ∉ S
  | [], _, _ => by simp
  | [x], h, _ => by
    intro z hz
    rw [List.mem_singleton.1 hz]
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    rw [h]; exact hu
  | x :: y :: l, h, hc => by
    rw [List.isChain_cons_cons] at hc
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hc.1.2.1
    · exact w15bBridge_avoid hu (y :: l) (by rwa [List.getLast?_cons_cons] at h) hc.2 z hz

/-- In the exterior graph the dart filter is automatic (the tail `p ∈ S` is isolated). -/
lemma w15bBridge_ex_dart {S : Finset V} {u p : V} (hu : u ∉ S) (hp : p ∈ S) {l : List V}
    (hl : IsLive (exG G S) u l) : l ∈ dartSet (exG G S) u p := by
  rw [w15bBridge_mem_dartSet]
  refine ⟨hl, fun h => ?_⟩
  have hmem : p ∈ l := List.mem_reverse.1 (List.mem_of_getElem? h)
  exact w15bBridge_avoid hu l hl.1 hl.2.2 p hmem hp

omit [Fintype V] [DecidableEq V] in
/-- `liveWt (m ++ τ) = liveWt (u :: τ) · dartWt m` for nonempty `m`, `τ`. -/
lemma w15bBridge_liveWt_append (d : ℕ) {m τ : List V} (hm : m ≠ []) (hτ : τ ≠ []) (u : V) :
    liveWt d (m ++ τ) = liveWt d (u :: τ) * dartWt d m := by
  have h1 := List.length_pos_iff.2 hm
  have h2 := List.length_pos_iff.2 hτ
  unfold liveWt dartWt
  rw [if_neg (by simp; omega), if_neg (by simp; omega)]
  rw [List.length_append, List.length_cons,
    show m.length + τ.length - 2 = (τ.length + 1 - 2) + (m.length - 1) by omega, pow_add]
  ring

/-- The fresh continuations of `l' ++ τ` in `G` are the dart continuations of `l'` in
`exG G V(τ)` (with tail `p ∈ τ`). -/
lemma w15bBridge_fresh_eq {τ : List V} {u p : V} (hu : u ∉ τ) (hp : p ∈ τ) {l : List V}
    (hl : IsLive (exG G τ.toFinset) u l) :
    freshNbrs G (l ++ τ) = dartFresh (exG G τ.toFinset) p l := by
  have hu' : u ∉ τ.toFinset := by simpa using hu
  have hav := w15bBridge_avoid hu' l hl.1 hl.2.2
  obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hl)
  have hv : v ∉ τ := by simpa using hav v (by simp)
  have hpn : p ∉ freshNbrs (exG G τ.toFinset) (v :: rest) := by
    simp [freshNbrs, w15bBridge_exG_adj, hp]
  have hdf : dartFresh (exG G τ.toFinset) p (v :: rest) =
      freshNbrs (exG G τ.toFinset) (v :: rest) := by
    unfold dartFresh; split_ifs
    · exact Finset.erase_eq_of_notMem hpn
    · rfl
  rw [hdf]
  ext w
  simp only [List.cons_append, freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
    w15bBridge_exG_adj, List.mem_toFinset, List.mem_cons, List.mem_append]
  tauto

/-- **The display law factorizes**: `Pr_G(P = l' ++ τ) = π(u :: τ) · Pr_{exG}(dart display = l')`. -/
lemma w15bBridge_disp_eq (d : ℕ) {τ : List V} (hτne : τ ≠ []) {u p : V} (hu : u ∉ τ)
    (hp : p ∈ τ) {l : List V} (hl : IsLive (exG G τ.toFinset) u l) :
    disp G d (l ++ τ) = liveWt d (u :: τ) * dartDisp (exG G τ.toFinset) d p l := by
  have hlne := live_ne_nil hl
  unfold disp dartDisp
  rw [w15bBridge_fresh_eq hu hp hl, w15bBridge_liveWt_append d hlne hτne u, mul_sub,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← List.cons_append, w15bBridge_liveWt_append d (List.cons_ne_nil w l) hτne u]

omit [Fintype V] [DecidableEq V] in
lemma w15bBridge_take_eq (e τ : List V) (u : V) :
    (e ++ u :: τ).take ((e ++ u :: τ).length - τ.length) = e ++ [u] := by
  rw [show e ++ u :: τ = (e ++ [u]) ++ τ by simp]
  exact List.take_left' (by simp; omega)

/-- `l' ↦ l' ++ τ` maps exterior displays into the suffix class of `u :: τ`. -/
lemma w15bBridge_append_mem {a : V} {τ : List V} (hτ : IsLive G a τ) {u : V}
    (hu : u ∈ freshNbrs G τ) {l : List V} (hl : IsLive (exG G τ.toFinset) u l) :
    l ++ τ ∈ sufCls G a (u :: τ) := by
  obtain ⟨y, τ', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτ)
  have hu' : G.Adj y u ∧ u ∉ y :: τ' := by
    simpa [freshNbrs] using hu
  have huS : u ∉ (y :: τ').toFinset := by simpa using hu'.2
  have hav := w15bBridge_avoid huS l hl.1 hl.2.2
  obtain ⟨L, rfl⟩ := List.getLast?_eq_some_iff.1 hl.1
  rw [mem_sufCls, mem_liveSet]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨L, by simp⟩⟩
  · rw [List.getLast?_append, hτ.1]; rfl
  · refine List.nodup_append.2 ⟨hl.2.1, hτ.2.1, fun z hz z' hz' hzz' => ?_⟩
    subst hzz'
    exact hav z hz (by simpa using hz')
  · refine List.isChain_append.2 ⟨List.IsChain.imp (fun _ _ h => h.1) hl.2.2, hτ.2.2, ?_⟩
    intro z hz z' hz'
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.mem_def, Option.some.injEq] at hz
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz'
    subst hz hz'
    exact hu'.1.symm

/-- `l ↦ l.take (|l| - |τ|)` maps the suffix class of `u :: τ` into the exterior displays. -/
lemma w15bBridge_take_mem {a : V} {τ : List V} {u p : V} (hu : u ∉ τ) (hp : p ∈ τ)
    {l : List V} (hl : l ∈ sufCls G a (u :: τ)) :
    l.take (l.length - τ.length) ∈ dartSet (exG G τ.toFinset) u p := by
  obtain ⟨hll, e, rfl⟩ := mem_sufCls.1 hl
  have hll' := (mem_liveSet G).1 hll
  rw [w15bBridge_take_eq]
  have hpre : (e ++ [u]) <+: (e ++ u :: τ) := ⟨τ, by simp⟩
  have hnd : ((e ++ [u]) ++ τ).Nodup := by simpa using hll'.2.1
  have hdis : ∀ z ∈ e ++ [u], z ∉ τ.toFinset := by
    intro z hz hzτ
    exact (List.nodup_append.1 hnd).2.2 z hz z (by simpa using hzτ) rfl
  refine w15bBridge_ex_dart (by simpa using hu) (by simpa using hp) ⟨by simp, ?_, ?_⟩
  · exact (List.nodup_append.1 hnd).1
  · exact (hll'.2.2.infix hpre.isInfix).imp_of_mem_imp
      (fun z z' hz hz' h => ⟨h, hdis z hz, hdis z' hz'⟩)

end exterior

end bridge

/-! ### The node -/

/-- **BRIDGE** (walks.md line 304: "after an allowed step one may continue the path with all
earlier restrictions dropped. The actual continuation is a prefix of this fresh path"; line 306:
"let `Q` be the resulting suffix starting at `X_{t+1}` with its incoming dart, killed also on
reaching `S`"). Type verbatim that of the template `bridge_node` (`WalksT2Sub.lean`). -/
theorem bridge_proof {d : ℕ} (hd : 2 ≤ d) : BridgeStmt d := by
  intro V _ _ G _ hdeg a τ hτ u hu
  have hd1 : 1 ≤ d := by omega
  have hτl := (mem_liveSet G).1 hτ
  have hτne := live_ne_nil hτl
  have hfacts : τ.headD a ∈ τ ∧ G.Adj u (τ.headD a) ∧ u ∉ τ := by
    obtain ⟨y, τ', rfl⟩ := List.exists_cons_of_ne_nil hτne
    simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨by simp, hu.1.symm, hu.2⟩
  obtain ⟨hp, hup, huτ⟩ := hfacts
  -- (a): the exact identity
  have hA : ∀ Φ : List V → ℝ,
      ∑ l ∈ sufCls G a (u :: τ), disp G d l * Φ l =
        liveWt d (u :: τ) *
          dartStopE (exG G τ.toFinset) d u (τ.headD a) (fun l' => Φ (l' ++ τ)) := by
    intro Φ
    unfold dartStopE
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (fun l' => l' ++ τ) (fun l => l.take (l.length - τ.length))
      ?_ ?_ ?_ ?_ ?_
    · intro l' hl'
      exact w15bBridge_append_mem hτl hu (w15bBridge_mem_dartSet.1 hl').1
    · intro l hl
      exact w15bBridge_take_mem huτ hp hl
    · intro l' _
      exact List.take_left' (by simp)
    · intro l hl
      obtain ⟨-, e, rfl⟩ := mem_sufCls.1 hl
      show List.take _ _ ++ τ = _
      rw [w15bBridge_take_eq]; simp
    · intro l' hl'
      show _ = disp G d (l' ++ τ) * Φ (l' ++ τ)
      rw [w15bBridge_disp_eq d hτne huτ hp (w15bBridge_mem_dartSet.1 hl').1, mul_assoc]
  refine ⟨hA, fun Φ _ => ?_⟩
  -- (b): (a) for `Φ ∘ take`, then the monotone coupling with the fresh dart walk of `G`
  have h1 : ∑ l ∈ sufCls G a (u :: τ), disp G d l * Φ (l.take (l.length - τ.length)) =
      liveWt d (u :: τ) * dartStopE (exG G τ.toFinset) d u (τ.headD a) Φ := by
    rw [hA (fun l => Φ (l.take (l.length - τ.length)))]
    congr 1
    unfold dartStopE
    refine Finset.sum_congr rfl fun l' _ => ?_
    congr 1
    exact congrArg Φ (List.take_left' (by simp))
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (liveWt_nonneg d _)
  exact w15bBridge_stop_le (H := exG G τ.toFinset) (fun _ _ h => h.1) hd1 hdeg hup Φ

/-- The template `bridge_node` of `WalksT2Sub.lean`, same name and same type (prover contract,
report §8.1); never import this file together with `WalksT2Sub.lean`. -/
theorem bridge_node {d : ℕ} (hd : 2 ≤ d) : BridgeStmt d := bridge_proof hd

end W15b
end Walks
end CritFPTAS
