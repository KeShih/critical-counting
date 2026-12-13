import CriticalCounting.HardCore.Walk.Visits.Good
import Mathlib.Order.Interval.Finset.Nat

/-!
# Restricted visits: trials from the trace and their port masses (Appendix C.1)

Paper, Appendix C.1:

> Fix a simple trace of length `k`, with vertex set `Γ`. Launch trials at each of the `d`
> nonincoming departure ports of its internal vertices. Stop at `Γ`, a repeat outside, or `l`
> steps. To bound the surviving mass ignore outside repeats. [...] The masses `a₁ = bR`,
> `a_{j+1} = a_j D C₀ R` satisfy `Σ_{j≤l} a_j = (b + Σ_{j<l} a_j D C₀)R ≤ 1ᵀ`. Thus each return port
> gets mass at most one, and surviving mass outside `Γ` is at most `Δm/l`, since it decreases
> with time. [...] The remaining clean returns pair by reversal [...]

Here everything is done on the trial paths themselves (no port matrices). A trial from the
departure dart `x → p` (`x ∈ Γ`) follows simple non-backtracking paths `π` (head first, ending
`[…, p, x]`), each step of weight `1/d`, stopped at the first vertex of `Γ`, at a repeat (the
stopped mass is simply lost), or at its `l`-th vertex of `S ∖ Γ` ("`l` steps" of the traced
walk). The trial paths are `Tr G S Γ l x p`: simple extensions `π` of `[p, x]` such that
`π.tail` (all vertices but the current end) meets `Γ` only in `x` and has at most `l` vertices
of `S`; they are the nodes of the trial tree, and the stopped ones are the returns (head in
`Γ`) and the survivors (`l + 1` vertices of `S`, head in `S ∖ Γ`).

## Main results

* `ret_add_surv_le_one`: per launch, (mass returning to `Γ`) + (surviving mass) `≤ 1`.
* `retD_symm`: **pairing by reversal**: the mass of trials from `x → p` returning to `y` through
  the port `u → y` equals the mass from `y → u` returning to `x` through `p → x`
  (`x, y ∈ Γ ⊆ S`).
* `port_le_one`: **each port gets mass at most one**: summed over any family of launches from
  `Γ`, the trial mass arriving through a fixed dart `u → y` is at most one (reversal + Kraft).
* `mass_Aj_antitone`, `l_mul_surv_le`: the mass reaching its `j`-th vertex of `S ∖ Γ`
  decreases in `j`, hence `l · (surviving mass) ≤ ` (mass ever at a vertex of `S ∖ Γ`).

## Deviations

* Trials stopped by a repeat of their own path are not followed further (the paper ignores
  outside repeats for the surviving-mass bound and counts them as collisions; here they are the
  deficit `1 − (returns) − (survivors)`, which is nonnegative by Kraft).
* A trial returning to its own launch vertex `x` repeats `x` and is part of that deficit.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Trial paths -/

/-- The weight `d^{−(|π| − 2)}` of a trial path (the first step, the launch, has weight one). -/
def w2 (d : ℕ) (π : List V) : ℝ := ((d : ℝ) ^ (π.length - 2))⁻¹

lemma w2_nonneg (π : List V) : 0 ≤ w2 d π := by unfold w2; positivity

lemma wt_pair (p x : V) (π : List V) : wt d [p, x] π = w2 d π := rfl

/-- The mass of a set of trial paths. -/
def ms (d : ℕ) (P : Finset (List V)) : ℝ := ∑ π ∈ P, w2 d π

lemma ms_nonneg (P : Finset (List V)) : 0 ≤ ms d P := sum_nonneg fun _ _ => w2_nonneg _

lemma ms_mono {P P' : Finset (List V)} (h : P ⊆ P') : ms d P ≤ ms d P' :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => w2_nonneg _

variable (S Γ : Finset V) (l : ℕ)

/-- The trial condition: `π.tail` meets `Γ` only in the launch vertex `x` and contains at most
`l` vertices of `S`. -/
def TrialOK (x : V) (π : List V) : Prop :=
  (∀ y ∈ π.tail, y ∈ Γ → y = x) ∧ π.tail.countP (· ∈ S) ≤ l

instance (x : V) : DecidablePred (TrialOK S Γ l x) := fun _ => by
  unfold TrialOK; infer_instance

variable (G) in
/-- Trial paths launched through the dart `x → p`. -/
def Tr (x p : V) : Finset (List V) := (allExt G [p, x]).filter (TrialOK S Γ l x)

variable (G) in
/-- Trial paths returning to `Γ`. -/
def Ret (x p : V) : Finset (List V) := (Tr G S Γ l x p).filter (HeadIn Γ)

variable (G) in
/-- Trial paths arriving through the dart `u → y` (head `y`, previous vertex `u`). -/
def RetD (x p y u : V) : Finset (List V) := (Tr G S Γ l x p).filter (fun π => π.take 2 = [y, u])

variable (G) in
/-- Trial paths at their `j`-th vertex of `S ∖ Γ` (`π` contains `j + 1` vertices of `S`). -/
def Aj (j : ℕ) (x p : V) : Finset (List V) :=
  (Tr G S Γ l x p).filter (fun π => HeadIn (S \ Γ) π ∧ π.countP (· ∈ S) = j + 1)

variable (G) in
/-- Trial paths at some vertex of `S ∖ Γ`. -/
def Out (x p : V) : Finset (List V) := (Tr G S Γ l x p).filter (HeadIn (S \ Γ))

variable {S Γ l}

lemma mem_Tr {x p : V} {π : List V} :
    π ∈ Tr G S Γ l x p ↔ SExt G [p, x] π ∧ TrialOK S Γ l x π := by
  simp [Tr, mem_allExt]

/-- Shape of an extension of `[p, x]`. -/
lemma shape {p x : V} {π : List V} (h : [p, x] <:+ π) : ∃ y m, π = y :: (m ++ [x]) := by
  obtain ⟨e, rfl⟩ := h
  cases e with
  | nil => exact ⟨p, [], rfl⟩
  | cons y e => exact ⟨y, e ++ [p], by simp⟩

lemma two_le_length {p x : V} {π : List V} (h : [p, x] <:+ π) : 2 ≤ π.length :=
  h.length_le

/-- A proper suffix of a trial path, itself a trial path, is alive: its head is not in `Γ` and it
has at most `l` vertices of `S`. -/
lemma alive_of_proper {x p : V} {π π' : List V} (hπ : π ∈ Tr G S Γ l x p)
    (hπ' : π' ∈ Tr G S Γ l x p) (hs : π <:+ π') (hne : π ≠ π') :
    ¬ HeadIn Γ π ∧ π.countP (· ∈ S) ≤ l := by
  rw [mem_Tr] at hπ hπ'
  obtain ⟨y', m', rfl⟩ := shape hπ'.1.1
  have hst : π <:+ m' ++ [x] := by
    rcases List.suffix_cons_iff.1 hs with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨y, m, rfl⟩ := shape hπ.1.1
  have hyx : y ≠ x := by
    intro h; subst h
    exact (List.nodup_cons.1 hπ.1.2.1).1 (by simp)
  refine ⟨fun hy => hyx (hπ'.2.1 y ?_ hy), ?_⟩
  · simp only [List.tail_cons]
    exact hst.subset (by simp)
  · exact (countP_le_of_suffix S hst).trans hπ'.2.2

/-- **Returns and survivors** of one launch have total mass at most one. -/
theorem ret_add_surv_le_one (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x p : V) :
    ms d (Ret G S Γ l x p) + ms d (Aj G S Γ l l x p) ≤ 1 := by
  have hdisj : Disjoint (Ret G S Γ l x p) (Aj G S Γ l l x p) := by
    rw [disjoint_left]
    intro π h1 h2
    simp only [Ret, Aj, mem_filter] at h1 h2
    obtain ⟨y, m, rfl⟩ := shape (mem_Tr.1 h1.1).1.1
    simp only [headIn_cons, mem_sdiff] at h1 h2
    exact h2.2.1.2 h1.2
  rw [ms, ms, ← sum_union hdisj]
  have := kraft (d := d) hd hdeg (q := [p, x]) (le_refl _) (Ret G S Γ l x p ∪ Aj G S Γ l l x p)
    (fun π hπ => by
      rcases mem_union.1 hπ with h | h
      · exact (mem_Tr.1 (mem_filter.1 h).1).1
      · exact (mem_Tr.1 (mem_filter.1 h).1).1)
    (by
      intro π hπ π' hπ' hs
      by_contra hne
      have hT : ∀ ρ ∈ Ret G S Γ l x p ∪ Aj G S Γ l l x p, ρ ∈ Tr G S Γ l x p := fun ρ hρ => by
        rcases mem_union.1 hρ with h | h
        · exact (mem_filter.1 h).1
        · exact (mem_filter.1 h).1
      obtain ⟨h1, h2⟩ := alive_of_proper (hT π hπ) (hT π' hπ') hs hne
      rcases mem_union.1 hπ with h | h
      · exact h1 (mem_filter.1 h).2
      · have := (mem_filter.1 h).2.2; omega)
  simpa only [wt_pair] using this

/-! ### Reversal -/

lemma isChain_reverse_adj {π : List V} (h : π.IsChain G.Adj) : π.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp fun _ _ hab => hab.symm

lemma rev_shape (y x : V) (m : List V) : (y :: (m ++ [x])).reverse = x :: (m.reverse ++ [y]) := by
  simp

/-- A trial path from `x → p` arriving through `u → y`, `y ∈ Γ`, reverses to a trial path from
`y → u` arriving through `p → x` (`x ∈ Γ`, `Γ ⊆ S`). -/
lemma reverse_mem_RetD (hΓS : Γ ⊆ S) {x p y u : V} (hx : x ∈ Γ) (hy : y ∈ Γ) {π : List V}
    (hπ : π ∈ RetD G S Γ l x p y u) : π.reverse ∈ RetD G S Γ l y u x p := by
  simp only [RetD, mem_filter, mem_Tr] at hπ ⊢
  obtain ⟨⟨⟨hsuf, hnd, hch⟩, hok1, hok2⟩, htake⟩ := hπ
  have hpre : [y, u] <+: π := by rw [← htake]; exact List.take_prefix _ _
  have hrevsuf : [u, y] <:+ π.reverse := by
    have := List.reverse_suffix.2 hpre
    simpa using this
  refine ⟨⟨⟨hrevsuf, List.nodup_reverse.2 hnd, isChain_reverse_adj hch⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨y', m, rfl⟩ := shape hsuf
    have hyy : y' = y := by
      obtain ⟨r, hr⟩ := hpre
      have := congrArg List.head? hr; simpa using this.symm
    subst hyy
    rw [rev_shape, List.tail_cons]
    intro z hz hzΓ
    rcases List.mem_append.1 hz with hz | hz
    · exfalso
      rw [List.mem_reverse] at hz
      have hzx := hok1 z (by simp [hz]) hzΓ
      subst hzx
      have := (List.nodup_cons.1 hnd).2
      exact (List.nodup_append.1 this).2.2 z hz z (by simp) rfl
    · exact List.mem_singleton.1 hz
  · obtain ⟨y', m, rfl⟩ := shape hsuf
    have hyy : y' = y := by
      obtain ⟨r, hr⟩ := hpre
      have := congrArg List.head? hr; simpa using this.symm
    subst hyy
    rw [rev_shape, List.tail_cons, List.countP_append, List.countP_reverse]
    simp only [List.tail_cons, List.countP_append] at hok2
    simp only [List.countP_singleton, decide_eq_true_eq, hΓS hx, hΓS hy, if_true] at hok2 ⊢
    omega
  · have := List.reverse_prefix.2 hsuf
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at this
    rw [List.prefix_iff_eq_take] at this
    simpa using this.symm

/-- **Pairing by reversal.** Trials from `x → p` arriving through `u → y` and trials from
`y → u` arriving through `p → x` have the same mass (`x, y ∈ Γ ⊆ S`). -/
theorem retD_symm (hΓS : Γ ⊆ S) {x p y u : V} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    ms d (RetD G S Γ l x p y u) = ms d (RetD G S Γ l y u x p) := by
  refine sum_nbij' List.reverse List.reverse (fun π hπ => reverse_mem_RetD hΓS hx hy hπ)
    (fun π hπ => reverse_mem_RetD hΓS hy hx hπ) (fun π _ => List.reverse_reverse π)
    (fun π _ => List.reverse_reverse π) (fun π _ => ?_)
  simp [w2]

/-- Facts about the reverse of a trial path arriving through `u → y`. -/
lemma sext_reverse {x p y u : V} {π : List V} (hπ : π ∈ Tr G S Γ l x p)
    (htake : π.take 2 = [y, u]) : SExt G [u, y] π.reverse := by
  rw [mem_Tr] at hπ
  have hpre : [y, u] <+: π := by rw [← htake]; exact List.take_prefix _ _
  refine ⟨?_, List.nodup_reverse.2 hπ.1.2.1, isChain_reverse_adj hπ.1.2.2⟩
  have := List.reverse_suffix.2 hpre
  simpa using this

/-- Trial paths from launches in `Γ`: one cannot be a proper prefix of another (in path order:
the reversed paths form an antichain). -/
lemma eq_of_prefix_trial {x p x' p' : V} (hx : x ∈ Γ) {π π' : List V}
    (hπ : π ∈ Tr G S Γ l x p) (hπ' : π' ∈ Tr G S Γ l x' p') (hpre : π <+: π') : π = π' := by
  obtain ⟨f, hf⟩ := hpre
  rcases eq_or_ne f [] with rfl | hfne
  · simpa using hf
  exfalso
  rw [mem_Tr] at hπ hπ'
  obtain ⟨y0, m, rfl⟩ := shape hπ.1.1
  obtain ⟨y1, m1, hπ'eq⟩ := shape hπ'.1.1
  have hxt : x ∈ π'.tail := by
    rw [← hf, List.tail_append_of_ne_nil (by simp)]
    simp
  have hxx := hπ'.2.1 x hxt hx
  subst hxx
  have hlast : f.getLast hfne = x := by
    have h1 : π'.getLast? = some x := by
      rw [hπ'eq, show y1 :: (m1 ++ [x]) = (y1 :: m1) ++ [x] by simp, List.getLast?_concat]
    rw [← hf, List.getLast?_append, List.getLast?_eq_some_getLast hfne] at h1
    simpa using h1
  have hnd := hπ'.1.2.1
  rw [← hf] at hnd
  exact (List.nodup_append.1 hnd).2.2 x (by simp) x (hlast ▸ List.getLast_mem hfne) rfl

/-- **Each port gets mass at most one.** For any family of launches `X a → P a` from `Γ`
(injective in `(X a, P a)`), the total trial mass arriving through a fixed dart `u → y` is at
most one. -/
theorem port_le_one (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {κ : Type*} (J : Finset κ)
    (X P : κ → V) (hX : ∀ a ∈ J, X a ∈ Γ)
    (hinj : ∀ a ∈ J, ∀ b ∈ J, X a = X b → P a = P b → a = b) (y u : V) :
    ∑ a ∈ J, ms d ((Tr G S Γ l (X a) (P a)).filter (fun π => π.take 2 = [y, u])) ≤ 1 := by
  set F : κ → Finset (List V) := fun a =>
    (Tr G S Γ l (X a) (P a)).filter (fun π => π.take 2 = [y, u]) with hF
  have hdisj : (J : Set κ).PairwiseDisjoint F := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro π h1 h2
    simp only [hF, mem_filter, mem_Tr] at h1 h2
    have h := List.suffix_of_suffix_length_le h1.1.1.1 h2.1.1.1 (by simp)
    have h' := h.eq_of_length (by simp)
    simp only [List.cons.injEq, and_true] at h'
    exact hab (hinj a ha b hb h'.2 h'.1)
  have hmem : ∀ π ∈ J.biUnion F, ∃ a ∈ J, π ∈ Tr G S Γ l (X a) (P a) ∧ π.take 2 = [y, u] := by
    intro π hπ
    obtain ⟨a, ha, hπ⟩ := mem_biUnion.1 hπ
    exact ⟨a, ha, (mem_filter.1 hπ).1, (mem_filter.1 hπ).2⟩
  calc ∑ a ∈ J, ms d (F a) = ∑ π ∈ J.biUnion F, w2 d π := by
        rw [sum_biUnion hdisj]; rfl
    _ = ∑ ρ ∈ (J.biUnion F).image List.reverse, wt d [u, y] ρ := by
        rw [sum_image (fun _ _ _ _ h => List.reverse_injective h)]
        refine sum_congr rfl fun π _ => ?_
        simp [wt, w2]
    _ ≤ 1 := by
        refine kraft hd hdeg (le_refl _) _ ?_ ?_
        · intro ρ hρ
          obtain ⟨π, hπ, rfl⟩ := mem_image.1 hρ
          obtain ⟨a, _, h1, h2⟩ := hmem π hπ
          exact sext_reverse h1 h2
        · intro ρ hρ ρ' hρ' hs
          obtain ⟨π, hπ, rfl⟩ := mem_image.1 hρ
          obtain ⟨π', hπ', rfl⟩ := mem_image.1 hρ'
          obtain ⟨a, ha, h1, _⟩ := hmem π hπ
          obtain ⟨b, _, h1', _⟩ := hmem π' hπ'
          rw [eq_of_prefix_trial (hX a ha) h1 h1' (List.reverse_suffix.1 hs)]

/-! ### The outside mass decreases -/

lemma Aj_anti (j : ℕ) (x p : V) : IsAnti (Aj G S Γ l j x p) := by
  intro π hπ π' hπ' hs
  by_contra hne
  simp only [Aj, mem_filter] at hπ hπ'
  have := countP_lt_of_suffix S hs hne (hπ'.2.1.mono sdiff_subset)
  omega

/-- The mass of trials at their `(j + 1)`-th vertex of `S ∖ Γ` is at most the mass at their
`j`-th. -/
theorem mass_Aj_antitone (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {j : ℕ} (hj : 1 ≤ j)
    (x p : V) : ms d (Aj G S Γ l (j + 1) x p) ≤ ms d (Aj G S Γ l j x p) := by
  have := kraft_cover (d := d) hd hdeg (q := [p, x]) (le_refl _) (Aj G S Γ l (j + 1) x p)
    (Aj G S Γ l j x p) (fun π hπ => (mem_Tr.1 (mem_filter.1 hπ).1).1) (Aj_anti _ _ _)
    (fun μ hμ => (mem_Tr.1 (mem_filter.1 hμ).1).1.1) ?_
  · simpa only [wt_pair, ms] using this
  intro π hπ
  simp only [Aj, mem_filter, mem_Tr] at hπ
  obtain ⟨⟨hsx, hok1, hok2⟩, hhead, hcnt⟩ := hπ
  obtain ⟨μ, hμπ, hμc, hμS⟩ := exists_suffix_countP S π (j + 1) (by omega) (by omega)
  have hμ2 : 2 ≤ μ.length := by
    have := List.countP_le_length (p := fun z => decide (z ∈ S)) (l := μ)
    omega
  have hpx : [p, x] <:+ μ := List.suffix_of_suffix_length_le hsx.1 hμπ (by simpa using hμ2)
  have hne : μ ≠ π := by intro h; subst h; omega
  obtain ⟨y', m', hπeq⟩ := shape hsx.1
  have hμt : μ <:+ π.tail := by
    rw [hπeq] at hμπ ⊢
    rcases List.suffix_cons_iff.1 hμπ with h | h
    · exact absurd (h.trans hπeq.symm) hne
    · exact h
  obtain ⟨z, m, hμeq⟩ := shape hpx
  have hzx : z ≠ x := by
    intro h; subst h
    have := hsx.2.1.sublist hμπ.sublist
    rw [hμeq] at this
    exact (List.nodup_cons.1 this).1 (by simp)
  refine ⟨μ, ?_, hμπ⟩
  simp only [Aj, mem_filter, mem_Tr]
  refine ⟨⟨hsx.of_suffix hpx hμπ, ?_, ?_⟩, ?_, hμc⟩
  · intro w hw hwΓ
    exact hok1 w (((List.tail_suffix μ).trans hμt).subset hw) hwΓ
  · exact (countP_le_of_suffix S ((List.tail_suffix μ).trans hμt)).trans hok2
  · rw [hμeq] at hμS ⊢
    refine mem_sdiff.2 ⟨hμS, fun hzΓ => hzx (hok1 z (hμt.subset ?_) hzΓ)⟩
    rw [hμeq]; simp

lemma mass_Aj_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x p : V) :
    ∀ k j, 1 ≤ j → j + k = l → ms d (Aj G S Γ l l x p) ≤ ms d (Aj G S Γ l j x p)
  | 0, j, _, h => by rw [show j = l by omega]
  | k + 1, j, hj, h =>
    (mass_Aj_le hd hdeg x p k (j + 1) (by omega) (by omega)).trans
      (mass_Aj_antitone hd hdeg hj x p)

/-- **Surviving mass:** `l · (mass at the l-th vertex of S ∖ Γ) ≤ (mass ever at S ∖ Γ)`. -/
theorem l_mul_surv_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x p : V) :
    (l : ℝ) * ms d (Aj G S Γ l l x p) ≤ ms d (Out G S Γ l x p) := by
  have hdisj : ((Icc 1 l : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j => Aj G S Γ l j x p) := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro π h1 h2
    simp only [Aj, mem_filter] at h1 h2
    exact hij (by omega)
  calc (l : ℝ) * ms d (Aj G S Γ l l x p)
      = ∑ _j ∈ Icc 1 l, ms d (Aj G S Γ l l x p) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ ∑ j ∈ Icc 1 l, ms d (Aj G S Γ l j x p) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        exact mass_Aj_le hd hdeg x p (l - j) j hj.1 (by omega)
    _ = ms d ((Icc 1 l).biUnion (fun j => Aj G S Γ l j x p)) := by
        rw [ms, sum_biUnion hdisj]; rfl
    _ ≤ ms d (Out G S Γ l x p) := by
        refine ms_mono fun π hπ => ?_
        obtain ⟨j, _, hπ⟩ := mem_biUnion.1 hπ
        simp only [Aj, Out, mem_filter] at hπ ⊢
        exact ⟨hπ.1, hπ.2.1⟩

end CriticalCounting.HardCore.Walk.Visits
