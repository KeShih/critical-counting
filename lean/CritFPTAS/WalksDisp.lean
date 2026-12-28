import CritFPTAS.WalksPhiFacts

/-!
# The law of the display (exact law of total probability)

* `sum_disp_ext`: `Σ_{l ⊒ τ} Pr(P = l) = π(τ)` for every live prefix `τ`;
* `visit_eq_disp`: `h(v) = Σ_l Pr(P = l) [v ∈ l]`;
* `gvec_eq_disp`: `g(q) = Σ_l Pr(P = l) [q allowed on l]`, i.e. `g = E b_P`;
* `sum_disp`: `Σ_l Pr(P = l) = 1`.
-/

namespace CritFPTAS
namespace Walks

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
lemma live_of_suffix {a : V} {τ l : List V} (hl : IsLive G a l) (hs : τ <:+ l) (hne : τ ≠ []) :
    IsLive G a τ := by
  refine ⟨?_, hl.2.1.sublist hs.sublist, hl.2.2.suffix hs⟩
  obtain ⟨e, rfl⟩ := hs
  have := hl.1
  rw [List.getLast?_append, List.getLast?_eq_some_getLast hne] at this
  rw [List.getLast?_eq_some_getLast hne]; simpa using this

omit [DecidableEq V] [Fintype V] in
lemma suffix_cons_inj {u u' : V} {τ l : List V} (h1 : (u :: τ) <:+ l) (h2 : (u' :: τ) <:+ l) :
    u = u' := by
  rw [List.suffix_iff_eq_drop] at h1 h2
  have : u :: τ = u' :: τ := by rw [h1, h2]; simp
  simpa using this

theorem sum_disp_ext (a : V) :
    ∀ τ : List V, IsLive G a τ →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l), disp G d l = liveWt d τ := by
  suffices H : ∀ k, ∀ τ : List V, IsLive G a τ → Fintype.card V + 1 - τ.length = k →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l), disp G d l = liveWt d τ from
    fun τ hτ => H _ τ hτ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hτ hk
    have hset : (liveSet G a).filter (fun l => τ <:+ l) = insert τ ((freshNbrs G τ).biUnion
        (fun u => (liveSet G a).filter (fun l => (u :: τ) <:+ l))) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion, mem_liveSet]
      constructor
      · rintro ⟨hl, hs⟩
        by_cases he : l = τ
        · exact Or.inl he
        · obtain ⟨u, hu, hsu⟩ := exists_fresh_of_suffix hτ hl hs he
          exact Or.inr ⟨u, hu, hl, hsu⟩
      · rintro (rfl | ⟨u, _, hl, hsu⟩)
        · exact ⟨hτ, List.suffix_refl _⟩
        · exact ⟨hl, (List.suffix_cons u τ).trans hsu⟩
    have hnotin : τ ∉ (freshNbrs G τ).biUnion
        (fun u => (liveSet G a).filter (fun l => (u :: τ) <:+ l)) := by
      simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
      intro u _ _ hs
      have := hs.length_le; simp at this
    have hdisj : Set.PairwiseDisjoint (freshNbrs G τ : Set V)
        (fun u => (liveSet G a).filter (fun l => (u :: τ) <:+ l)) := by
      intro u _ u' _ huu'
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl hl'
      exact huu' (suffix_cons_inj (Finset.mem_filter.1 hl).2 (Finset.mem_filter.1 hl').2)
    rw [hset, Finset.sum_insert hnotin, Finset.sum_biUnion hdisj]
    have hrec : ∀ u ∈ freshNbrs G τ,
        ∑ l ∈ (liveSet G a).filter (fun l => (u :: τ) <:+ l), disp G d l = liveWt d (u :: τ) := by
      intro u hu
      have hu' := live_cons_fresh hτ hu
      have hlen : (u :: τ).length ≤ Fintype.card V := hu'.2.1.length_le_card
      exact ih _ (by simp only [List.length_cons] at hlen ⊢; omega) (u :: τ) hu' rfl
    rw [Finset.sum_congr rfl hrec, disp]; ring

/-- For a live display `l`, the number of live suffixes of `l` with head `v` is `[v ∈ l]`. -/
lemma count_suffix_head {a : V} {l : List V} (hl : IsLive G a l) (v : V) (P : List V → Prop)
    [DecidablePred P] (hex : ∃ τ, τ <:+ l ∧ τ.head? = some v ∧ P τ) :
    ∑ τ ∈ liveSet G a, (if τ <:+ l ∧ τ.head? = some v ∧ P τ then (1 : ℝ) else 0) = 1 := by
  · obtain ⟨τ, hs, hh, hP⟩ := hex
    have hne : τ ≠ [] := by rintro rfl; simp at hh
    rw [Finset.sum_eq_single τ]
    · rw [if_pos ⟨hs, hh, hP⟩]
    · intro τ' _ hτ'
      rw [if_neg]
      rintro ⟨hs', hh', -⟩
      apply hτ'
      -- two suffixes of a nodup list with the same head are equal
      rw [List.suffix_iff_eq_drop] at hs hs'
      set i := l.length - τ.length
      set i' := l.length - τ'.length
      have hne' : τ' ≠ [] := by rintro rfl; simp at hh'
      have hi : i < l.length := by
        have : 0 < τ.length := List.length_pos_iff.2 hne
        have := hs ▸ (List.length_drop (l := l) (i := i)); omega
      have hi' : i' < l.length := by
        have : 0 < τ'.length := List.length_pos_iff.2 hne'
        have := hs' ▸ (List.length_drop (l := l) (i := i')); omega
      have e1 : l[i] = v := by
        rw [hs, List.head?_drop, List.getElem?_eq_getElem hi] at hh; simpa using hh
      have e2 : l[i'] = v := by
        rw [hs', List.head?_drop, List.getElem?_eq_getElem hi'] at hh'; simpa using hh'
      have : i = i' := (List.Nodup.getElem_inj_iff hl.2.1).1 (e1.trans e2.symm)
      rw [hs, hs', this]
    · intro h; exact absurd ((mem_liveSet G).2 (live_of_suffix hl hs hne)) h

omit [DecidableRel G.Adj] in
lemma count_suffix_head_zero {l : List V} (v : V) (P : List V → Prop)
    [DecidablePred P] (L : Finset (List V)) (hex : ¬ ∃ τ, τ <:+ l ∧ τ.head? = some v ∧ P τ) :
    ∑ τ ∈ L, (if τ <:+ l ∧ τ.head? = some v ∧ P τ then (1 : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun τ _ => by rw [if_neg]; rintro ⟨hs, hh, hP⟩; exact hex ⟨τ, hs, hh, hP⟩

/-- Swap a prefix sum into a display sum. -/
lemma sum_prefix_eq_disp (a : V)
    (F : List V → ℝ) :
    ∑ τ ∈ liveSet G a, liveWt d τ * F τ =
      ∑ l ∈ liveSet G a, disp G d l * ∑ τ ∈ liveSet G a, (if τ <:+ l then F τ else 0) := by
  have h1 : ∀ τ ∈ liveSet G a, liveWt d τ * F τ =
      ∑ l ∈ liveSet G a, disp G d l * (if τ <:+ l then F τ else 0) := by
    intro τ hτ
    rw [← sum_disp_ext a τ ((mem_liveSet G).1 hτ), Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

/-- `h(v) = Σ_l Pr(P = l) [v ∈ l]`. -/
theorem visit_eq_disp (a v : V) :
    visit G d a v = ∑ l ∈ liveSet G a, disp G d l * (if v ∈ l then 1 else 0) := by
  have := sum_prefix_eq_disp (G := G) (d := d) a (fun τ => if τ.head? = some v then (1 : ℝ) else 0)
  rw [visit, Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hll := (mem_liveSet G).1 hl
  have : ∑ τ ∈ liveSet G a, (if τ <:+ l then (if τ.head? = some v then (1 : ℝ) else 0) else 0) =
      ∑ τ ∈ liveSet G a, (if τ <:+ l ∧ τ.head? = some v ∧ True then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp_all
  rw [this]
  have hiff : (∃ τ, τ <:+ l ∧ τ.head? = some v ∧ True) ↔ v ∈ l := by
    constructor
    · rintro ⟨τ, hs, hh, -⟩; exact hs.subset (List.mem_of_mem_head? hh)
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ⟨l.drop i, List.drop_suffix _ _,
        by rw [List.head?_drop, List.getElem?_eq_getElem hi], trivial⟩
  by_cases hv : v ∈ l
  · rw [count_suffix_head hll v (fun _ => True) (hiff.2 hv), if_pos hv, mul_one]
  · rw [count_suffix_head_zero v (fun _ => True) _ (fun h => hv (hiff.1 h)), if_neg hv, mul_zero]

/-- `Σ_l Pr(P = l) = 1`. -/
theorem sum_disp (a : V) : ∑ l ∈ liveSet G a, disp G d l = 1 := by
  have h := sum_disp_ext (G := G) (d := d) a [a] ((mem_liveSet G).1 (singleton_live a))
  have hf : (liveSet G a).filter (fun l => [a] <:+ l) = liveSet G a :=
    Finset.filter_true_of_mem fun l hl => suffix_start ((mem_liveSet G).1 hl)
  rw [hf] at h; rw [h]; simp [liveWt]

open Classical in
/-- `g = E b_P`: `g(q) = Σ_l Pr(P = l) [q allowed on l]`. -/
theorem gvec_eq_disp (σ : SlotLabel G d) (a : V) (q : V × Fin (d + 1)) :
    gvec σ a q = ∑ l ∈ liveSet G a, disp G d l * (if allowedIn σ l q then 1 else 0) := by
  classical
  have := sum_prefix_eq_disp (G := G) (d := d) a
    (fun τ => if τ.head? = some q.1 ∧ allowedPort σ τ q.2 then (1 : ℝ) else 0)
  have hg : gvec σ a q = ∑ τ ∈ liveSet G a,
      liveWt d τ * (if τ.head? = some q.1 ∧ allowedPort σ τ q.2 then (1 : ℝ) else 0) := by
    rw [gvec, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h1 : τ.head? = some q.1 <;> by_cases h2 : allowedPort σ τ q.2 <;> simp [h1, h2]
  rw [hg, this]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hll := (mem_liveSet G).1 hl
  have e : ∑ τ ∈ liveSet G a, (if τ <:+ l then
      (if τ.head? = some q.1 ∧ allowedPort σ τ q.2 then (1 : ℝ) else 0) else 0) =
      ∑ τ ∈ liveSet G a, (if τ <:+ l ∧ τ.head? = some q.1 ∧ allowedPort σ τ q.2
        then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun τ _ => by
      by_cases h0 : τ <:+ l <;> by_cases h1 : τ.head? = some q.1 <;>
        by_cases h2 : allowedPort σ τ q.2 <;> simp [h0, h1, h2]
  rw [e]
  by_cases hq : allowedIn σ l q
  · rw [count_suffix_head hll q.1 (fun τ => allowedPort σ τ q.2) hq, if_pos hq]
  · rw [count_suffix_head_zero q.1 (fun τ => allowedPort σ τ q.2) _ hq, if_neg hq]

end Walks
end CritFPTAS
