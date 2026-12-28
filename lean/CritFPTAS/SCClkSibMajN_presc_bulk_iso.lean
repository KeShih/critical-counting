import CritFPTAS.SCClkSibMajN_presc_bulk_tree

/-!
# SIB-MAJ `presc_bulk`, part ISO: two regular tree balls with a geodesic are isomorphic (sorry-free)

`PBInst H x d D c pos`: the `D`-ball of `H` about `x` is a tree, every vertex of it has degree
`d+1`, and `pos 0, …, pos (2c)` is a path through `x = pos c` with `dist(x, pos i) = |i − c|`.
`pb_iso`: for two such instances and `r ≤ D` there is a map `e` that is a graph isomorphism of the
`r`-balls preserving levels and sending `pos₁ i` to `pos₂ i` (SIBMAJ-design.md §4 PRESC-BULK:
the comparison with an arbitrary bulk instance needs the local configuration to be the same).
Built level by level: children sets have the same size (`pb_card_children`), matched by a
bijection that respects the window (`pb_ext_bij`).

Reused: `PB.pb_par_ex`, `pb_par_uniq`, `pb_no_level`, `pb_card_children` (part TREE); Mathlib
`Fintype.equivOfCardEq`, `Finset.surj_on_of_inj_on_of_card_le`, `Finset.card_image_of_injOn`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS.SCClkSib.SM.PB

/-- Extend an injective matching of `I`-indexed points to a bijection `C → C'`. -/
theorem pb_ext_bij {α β : Type} [DecidableEq α] [DecidableEq β] (y₀ : β) (C : Finset α)
    (C' : Finset β) (hcard : C.card = C'.card) (I : Finset ℕ) (a : ℕ → α) (b : ℕ → β)
    (ha : ∀ i ∈ I, a i ∈ C) (hb : ∀ i ∈ I, b i ∈ C')
    (hai : ∀ i ∈ I, ∀ i' ∈ I, a i = a i' → i = i') (hbi : ∀ i ∈ I, ∀ i' ∈ I, b i = b i' → i = i') :
    ∃ σ : α → β, (∀ v ∈ C, σ v ∈ C') ∧ (∀ v ∈ C, ∀ v' ∈ C, σ v = σ v' → v = v') ∧
      ∀ i ∈ I, σ (a i) = b i := by
  classical
  set A := I.image a
  set A' := I.image b
  have hA : A ⊆ C := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; exact ha i hi
  have hA' : A' ⊆ C' := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; exact hb i hi
  have hcA : A.card = I.card := card_image_of_injOn fun i hi i' hi' h => hai i hi i' hi' h
  have hcA' : A'.card = I.card := card_image_of_injOn fun i hi i' hi' h => hbi i hi i' hi' h
  have hcD : Fintype.card {v // v ∈ C \ A} = Fintype.card {v // v ∈ C' \ A'} := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff_of_subset hA, card_sdiff_of_subset hA',
      hcA, hcA', hcard]
  let g := Fintype.equivOfCardEq hcD
  let σ : α → β := fun v =>
    if hv : v ∈ A then b (Classical.choose (mem_image.1 hv))
    else if hD : v ∈ C \ A then (g ⟨v, hD⟩).1 else y₀
  have hσA : ∀ v (hv : v ∈ A), σ v = b (Classical.choose (mem_image.1 hv)) := fun v hv => by
    simp only [σ, dif_pos hv]
  have hσD : ∀ v (hD : v ∈ C \ A), σ v = (g ⟨v, hD⟩).1 := fun v hD => by
    simp only [σ, dif_neg (mem_sdiff.1 hD).2, dif_pos hD]
  refine ⟨σ, fun v hv => ?_, fun v hv v' hv' h => ?_, fun i hi => ?_⟩
  · by_cases hvA : v ∈ A
    · rw [hσA v hvA]
      exact hb _ (Classical.choose_spec (mem_image.1 hvA)).1
    · rw [hσD v (mem_sdiff.2 ⟨hv, hvA⟩)]
      exact (mem_sdiff.1 (g ⟨v, mem_sdiff.2 ⟨hv, hvA⟩⟩).2).1
  · by_cases hvA : v ∈ A <;> by_cases hvA' : v' ∈ A
    · rw [hσA v hvA, hσA v' hvA'] at h
      have s1 := Classical.choose_spec (mem_image.1 hvA)
      have s2 := Classical.choose_spec (mem_image.1 hvA')
      have := hbi _ s1.1 _ s2.1 h
      rw [← s1.2, ← s2.2, this]
    · exfalso
      rw [hσA v hvA, hσD v' (mem_sdiff.2 ⟨hv', hvA'⟩)] at h
      have hm := (mem_sdiff.1 (g ⟨v', mem_sdiff.2 ⟨hv', hvA'⟩⟩).2).2
      rw [← h] at hm
      exact hm (mem_image.2 ⟨_, (Classical.choose_spec (mem_image.1 hvA)).1, rfl⟩)
    · exfalso
      rw [hσA v' hvA', hσD v (mem_sdiff.2 ⟨hv, hvA⟩)] at h
      have hm := (mem_sdiff.1 (g ⟨v, mem_sdiff.2 ⟨hv, hvA⟩⟩).2).2
      rw [h] at hm
      exact hm (mem_image.2 ⟨_, (Classical.choose_spec (mem_image.1 hvA')).1, rfl⟩)
    · rw [hσD v (mem_sdiff.2 ⟨hv, hvA⟩), hσD v' (mem_sdiff.2 ⟨hv', hvA'⟩)] at h
      have := g.injective (Subtype.ext h)
      exact congrArg Subtype.val this
  · have hm : a i ∈ A := mem_image.2 ⟨i, hi, rfl⟩
    rw [hσA _ hm]
    have s := Classical.choose_spec (mem_image.1 hm)
    rw [hai _ s.1 _ hi s.2]

/-- A regular tree ball with a geodesic window through its centre. -/
structure PBInst {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V) (d D c : ℕ) (pos : ℕ → V) : Prop where
  tree : BallTree H x D
  reg : ∀ y, H.edist x y ≤ D → H.degree y = d + 1
  dist : ∀ i, i ≤ 2 * c → H.edist x (pos i) = (((i - c) + (c - i) : ℕ) : ℕ∞)
  adj : ∀ i, 1 ≤ i → i ≤ 2 * c → H.Adj (pos (i - 1)) (pos i)
  inj : ∀ i, i ≤ 2 * c → ∀ i', i' ≤ 2 * c → pos i = pos i' → i = i'

theorem pb_le_succ {e : ℕ∞} {j : ℕ} (h : e ≤ ((j + 1 : ℕ) : ℕ∞)) :
    e ≤ (j : ℕ∞) ∨ e = ((j + 1 : ℕ) : ℕ∞) := by
  induction e using ENat.recTopCoe with
  | top => exact absurd h (by simp)
  | coe t =>
    have : t ≤ j + 1 := by exact_mod_cast h
    rcases (by omega : t ≤ j ∨ t = j + 1) with h1 | h1
    · left; exact_mod_cast h1
    · right; rw [h1]

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- The isomorphism property of `e` on the `r`-balls. -/
def PBIso (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) (c : ℕ)
    (pos₁ : ℕ → V₁) (pos₂ : ℕ → V₂) (r : ℕ) (e : V₁ → V₂) : Prop :=
  (∀ v, H₁.edist x₁ v ≤ r → H₂.edist x₂ (e v) = H₁.edist x₁ v) ∧
  (∀ v v', H₁.edist x₁ v ≤ r → H₁.edist x₁ v' ≤ r → e v = e v' → v = v') ∧
  (∀ v', H₂.edist x₂ v' ≤ r → ∃ v, H₁.edist x₁ v ≤ r ∧ e v = v') ∧
  (∀ u v, H₁.edist x₁ u ≤ r → H₁.edist x₁ v ≤ r → (H₁.Adj u v ↔ H₂.Adj (e u) (e v))) ∧
  (∀ i, i ≤ 2 * c → (i - c) + (c - i) ≤ r → e (pos₁ i) = pos₂ i)

variable {H₁ : SimpleGraph V₁} [DecidableRel H₁.Adj] {H₂ : SimpleGraph V₂} [DecidableRel H₂.Adj]
  {x₁ : V₁} {x₂ : V₂} {d D c : ℕ} {pos₁ : ℕ → V₁} {pos₂ : ℕ → V₂}

/-- The window point `pos i` at level `j+1` is a child of a window point at level `j`, and the
matching child of the image is `pos₂ i`. -/
theorem pb_pos_child (I₁ : PBInst H₁ x₁ d D c pos₁) (I₂ : PBInst H₂ x₂ d D c pos₂) {j : ℕ}
    (hjD : j + 1 ≤ D) {e : V₁ → V₂} (he : ∀ i, i ≤ 2 * c → (i - c) + (c - i) ≤ j →
      e (pos₁ i) = pos₂ i) {y : V₁} (hy : H₁.edist x₁ y = j) {i : ℕ} (hi : i ≤ 2 * c)
    (hmem : pos₁ i ∈ pbCh H₁ x₁ j y) : pos₂ i ∈ pbCh H₂ x₂ j (e y) := by
  classical
  simp only [pbCh, mem_filter, mem_univ, true_and] at hmem ⊢
  obtain ⟨hadj, hlev⟩ := hmem
  rw [I₁.dist i hi] at hlev
  have hw : (i - c) + (c - i) = j + 1 := by exact_mod_cast hlev
  refine ⟨?_, by rw [I₂.dist i hi]; exact_mod_cast hw⟩
  rcases (by omega : c < i ∨ i < c) with hci | hci
  · have h1 : H₁.Adj (pos₁ (i - 1)) (pos₁ i) := I₁.adj i (by omega) hi
    have h2 : H₁.edist x₁ (pos₁ (i - 1)) = j := by
      rw [I₁.dist (i - 1) (by omega)]; congr 1; omega
    have hyeq : y = pos₁ (i - 1) := pb_par_uniq I₁.tree hjD (by rw [I₁.dist i hi]; exact_mod_cast hw)
      hadj h1 hy h2
    rw [hyeq, he (i - 1) (by omega) (by omega)]
    exact I₂.adj i (by omega) hi
  · have h1 : H₁.Adj (pos₁ (i + 1 - 1)) (pos₁ (i + 1)) := I₁.adj (i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have h2 : H₁.edist x₁ (pos₁ (i + 1)) = j := by
      rw [I₁.dist (i + 1) (by omega)]; congr 1; omega
    have hyeq : y = pos₁ (i + 1) := pb_par_uniq I₁.tree hjD (by rw [I₁.dist i hi]; exact_mod_cast hw)
      hadj h1.symm hy h2
    rw [hyeq, he (i + 1) (by omega) (by omega)]
    have := I₂.adj (i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at this
    exact this.symm

theorem pb_iso_zero (I₁ : PBInst H₁ x₁ d D c pos₁) (I₂ : PBInst H₂ x₂ d D c pos₂) :
    PBIso H₁ H₂ x₁ x₂ c pos₁ pos₂ 0 (fun _ => x₂) := by
  have hz1 : ∀ v, H₁.edist x₁ v ≤ ((0 : ℕ) : ℕ∞) → v = x₁ := fun v h =>
    ((SimpleGraph.edist_eq_zero_iff).1 (le_antisymm (by exact_mod_cast h) (zero_le))).symm
  have hz2 : ∀ v, H₂.edist x₂ v ≤ ((0 : ℕ) : ℕ∞) → v = x₂ := fun v h =>
    ((SimpleGraph.edist_eq_zero_iff).1 (le_antisymm (by exact_mod_cast h) (zero_le))).symm
  refine ⟨fun v hv => ?_, fun v v' hv hv' _ => ?_, fun v' hv' => ?_, fun u v hu hv => ?_,
    fun i hi hic => ?_⟩
  · rw [hz1 v hv, SimpleGraph.edist_self, SimpleGraph.edist_self]
  · rw [hz1 v hv, hz1 v' hv']
  · exact ⟨x₁, by simp, (hz2 v' hv').symm⟩
  · rw [hz1 u hu, hz1 v hv]
    exact ⟨fun h => absurd h (H₁.loopless.irrefl _), fun h => absurd h (H₂.loopless.irrefl _)⟩
  · have hic' : i = c := by omega
    subst hic'
    have := I₂.dist i hi
    simp only [Nat.sub_self, add_zero] at this
    exact (SimpleGraph.edist_eq_zero_iff).1 (by exact_mod_cast this)

theorem pb_iso_succ (I₁ : PBInst H₁ x₁ d D c pos₁) (I₂ : PBInst H₂ x₂ d D c pos₂) {j : ℕ}
    (hjD : j + 1 ≤ D) {e : V₁ → V₂} (he : PBIso H₁ H₂ x₁ x₂ c pos₁ pos₂ j e) :
    ∃ e', PBIso H₁ H₂ x₁ x₂ c pos₁ pos₂ (j + 1) e' := by
  classical
  obtain ⟨eD, eI, eS, eA, eP⟩ := he
  -- parents
  have hpar : ∀ v, ∃ p, H₁.edist x₁ v = ((j + 1 : ℕ) : ℕ∞) → H₁.Adj p v ∧ H₁.edist x₁ p = j := by
    intro v
    by_cases h : H₁.edist x₁ v = ((j + 1 : ℕ) : ℕ∞)
    · obtain ⟨p, hp⟩ := pb_par_ex h; exact ⟨p, fun _ => hp⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose par hpar using hpar
  -- matchings of children
  have hsig : ∀ y, ∃ σ : V₁ → V₂, H₁.edist x₁ y = j →
      (∀ v ∈ pbCh H₁ x₁ j y, σ v ∈ pbCh H₂ x₂ j (e y)) ∧
      (∀ v ∈ pbCh H₁ x₁ j y, ∀ v' ∈ pbCh H₁ x₁ j y, σ v = σ v' → v = v') ∧
      ∀ i ∈ (range (2 * c + 1)).filter (fun i => pos₁ i ∈ pbCh H₁ x₁ j y), σ (pos₁ i) = pos₂ i := by
    intro y
    by_cases hy : H₁.edist x₁ y = j
    · have hyj : H₂.edist x₂ (e y) = j := by rw [eD y hy.le, hy]
      have hc1 := pb_card_children I₁.tree hjD hy (I₁.reg y (by rw [hy]; exact_mod_cast (by omega : j ≤ D)))
      have hc2 := pb_card_children I₂.tree hjD hyj
        (I₂.reg (e y) (by rw [hyj]; exact_mod_cast (by omega : j ≤ D)))
      obtain ⟨σ, h1, h2, h3⟩ := pb_ext_bij x₂ (pbCh H₁ x₁ j y) (pbCh H₂ x₂ j (e y))
        (by rw [hc1, hc2]) ((range (2 * c + 1)).filter (fun i => pos₁ i ∈ pbCh H₁ x₁ j y))
        pos₁ pos₂ (fun i hi => (mem_filter.1 hi).2)
        (fun i hi => pb_pos_child I₁ I₂ hjD eP hy (by have := (mem_filter.1 hi).1; simp at this; omega)
          (mem_filter.1 hi).2)
        (fun i hi i' hi' h => I₁.inj i (by have := (mem_filter.1 hi).1; simp at this; omega) i'
          (by have := (mem_filter.1 hi').1; simp at this; omega) h)
        (fun i hi i' hi' h => I₂.inj i (by have := (mem_filter.1 hi).1; simp at this; omega) i'
          (by have := (mem_filter.1 hi').1; simp at this; omega) h)
      exact ⟨σ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => x₂, fun h => absurd h hy⟩
  choose σ hσ using hsig
  let e' : V₁ → V₂ := fun v => if H₁.edist x₁ v ≤ j then e v else σ (par v) v
  have he'1 : ∀ v, H₁.edist x₁ v ≤ j → e' v = e v := fun v h => by simp only [e', if_pos h]
  have he'2 : ∀ v, H₁.edist x₁ v = ((j + 1 : ℕ) : ℕ∞) → e' v = σ (par v) v := fun v h => by
    have : ¬ H₁.edist x₁ v ≤ j := by rw [h]; exact_mod_cast (by omega : ¬ j + 1 ≤ j)
    simp only [e', if_neg this]
  -- the new vertex lies in the children of the image of its parent
  have hnew : ∀ v, H₁.edist x₁ v = ((j + 1 : ℕ) : ℕ∞) →
      v ∈ pbCh H₁ x₁ j (par v) ∧ e' v ∈ pbCh H₂ x₂ j (e (par v)) := by
    intro v hv
    have hm : v ∈ pbCh H₁ x₁ j (par v) := by
      simp only [pbCh, mem_filter, mem_univ, true_and]; exact ⟨(hpar v hv).1, hv⟩
    exact ⟨hm, by rw [he'2 v hv]; exact (hσ (par v) (hpar v hv).2).1 v hm⟩
  have hch : ∀ {y : V₂} {w : V₂}, w ∈ pbCh H₂ x₂ j y → H₂.Adj y w ∧
      H₂.edist x₂ w = ((j + 1 : ℕ) : ℕ∞) := fun h => by
    simp only [pbCh, mem_filter, mem_univ, true_and] at h; exact h
  have hpj : ∀ v, H₁.edist x₁ v = ((j + 1 : ℕ) : ℕ∞) → H₁.edist x₁ (par v) ≤ j := fun v hv =>
    le_of_eq (hpar v hv).2
  -- levels
  have hD' : ∀ v, H₁.edist x₁ v ≤ ((j + 1 : ℕ) : ℕ∞) → H₂.edist x₂ (e' v) = H₁.edist x₁ v := by
    intro v hv
    rcases pb_le_succ hv with h | h
    · rw [he'1 v h, eD v h]
    · rw [h]; exact (hch (hnew v h).2).2
  -- adjacency helper: `u` inside, `v` new
  have hA1 : ∀ u v, H₁.edist x₁ u ≤ j → H₁.edist x₁ v = ((j + 1 : ℕ) : ℕ∞) →
      (H₁.Adj u v ↔ H₂.Adj (e' u) (e' v)) := by
    intro u v hu hv
    rw [he'1 u hu]
    obtain ⟨hvm, hve⟩ := hnew v hv
    constructor
    · intro huv
      obtain ⟨t, ht, -, ht2⟩ := pb_nbr_level huv.symm hv
      have htu : t = j := by
        rw [ht] at hu; have : t ≤ j := by exact_mod_cast hu
        omega
      subst htu
      have := pb_par_uniq I₁.tree hjD hv huv (hpar v hv).1 ht (hpar v hv).2
      rw [this]; exact (hch hve).1
    · intro h2
      have hl2 := (hch hve).2
      have hu2 : H₂.edist x₂ (e u) = H₁.edist x₁ u := eD u hu
      obtain ⟨t, ht, -, ht2⟩ := pb_nbr_level h2.symm hl2
      have htu : t = j := by
        rw [ht] at hu2; rw [← hu2] at hu; have : t ≤ j := by exact_mod_cast hu
        omega
      subst htu
      have hpe : H₂.edist x₂ (e (par v)) = t := by rw [eD _ (hpj v hv), (hpar v hv).2]
      have := pb_par_uniq I₂.tree hjD hl2 h2 (hch hve).1 ht hpe
      have hup := eI u (par v) hu (hpj v hv) this
      rw [hup]; exact (hpar v hv).1
  refine ⟨e', hD', ?_, ?_, ?_, ?_⟩
  · -- injective
    intro v v' hv hv' h
    rcases pb_le_succ hv with h1 | h1 <;> rcases pb_le_succ hv' with h2 | h2
    · rw [he'1 v h1, he'1 v' h2] at h; exact eI v v' h1 h2 h
    · exfalso
      have := hD' v hv; rw [h, hD' v' hv', h2] at this; rw [← this] at h1
      exact absurd h1 (by exact_mod_cast (by omega : ¬ j + 1 ≤ j))
    · exfalso
      have := hD' v' hv'; rw [← h, hD' v hv, h1] at this; rw [← this] at h2
      exact absurd h2 (by exact_mod_cast (by omega : ¬ j + 1 ≤ j))
    · obtain ⟨hm1, hi1⟩ := hnew v h1
      obtain ⟨hm2, hi2⟩ := hnew v' h2
      rw [h] at hi1
      have hp1 : H₂.edist x₂ (e (par v)) = j := by rw [eD _ (hpj v h1), (hpar v h1).2]
      have hp2 : H₂.edist x₂ (e (par v')) = j := by rw [eD _ (hpj v' h2), (hpar v' h2).2]
      have hpe := pb_par_uniq I₂.tree hjD (hch hi2).2 (hch hi1).1 (hch hi2).1 hp1 hp2
      have hpp := eI _ _ (hpj v h1) (hpj v' h2) hpe
      rw [he'2 v h1, he'2 v' h2, hpp] at h
      rw [hpp] at hm1
      exact (hσ (par v') (hpar v' h2).2).2.1 v hm1 v' hm2 h
  · -- surjective
    intro v' hv'
    rcases pb_le_succ hv' with h1 | h1
    · obtain ⟨v, hv, rfl⟩ := eS v' h1
      exact ⟨v, hv.trans (by exact_mod_cast (by omega : j ≤ j + 1)), he'1 v hv⟩
    · obtain ⟨p', hp'a, hp'j⟩ := pb_par_ex h1
      obtain ⟨p, hp, rfl⟩ := eS p' (le_of_eq hp'j)
      have hpj' : H₁.edist x₁ p = j := by rw [← eD p hp, hp'j]
      obtain ⟨h1σ, h2σ, -⟩ := hσ p hpj'
      have hc1 := pb_card_children I₁.tree hjD hpj' (I₁.reg p (by rw [hpj']; exact_mod_cast (by omega : j ≤ D)))
      have hc2 := pb_card_children I₂.tree hjD hp'j
        (I₂.reg (e p) (by rw [hp'j]; exact_mod_cast (by omega : j ≤ D)))
      have hmem : v' ∈ pbCh H₂ x₂ j (e p) := by
        simp only [pbCh, mem_filter, mem_univ, true_and]; exact ⟨hp'a, h1⟩
      obtain ⟨v, hvm, hveq⟩ := surj_on_of_inj_on_of_card_le (fun v _ => σ p v)
        (fun v hv => h1σ v hv) (fun a₁ a₂ ha₁ ha₂ h => h2σ a₁ ha₁ a₂ ha₂ h)
        (by rw [hc1, hc2]) v' hmem
      have hvl : H₁.edist x₁ v = ((j + 1 : ℕ) : ℕ∞) := by
        simp only [pbCh, mem_filter, mem_univ, true_and] at hvm; exact hvm.2
      have hpv : par v = p := pb_par_uniq I₁.tree hjD hvl (hpar v hvl).1
        (by simp only [pbCh, mem_filter, mem_univ, true_and] at hvm; exact hvm.1)
        (hpar v hvl).2 hpj'
      exact ⟨v, le_of_eq hvl, by rw [he'2 v hvl, hpv, hveq]⟩
  · -- adjacency
    intro u v hu hv
    rcases pb_le_succ hu with h1 | h1 <;> rcases pb_le_succ hv with h2 | h2
    · rw [he'1 u h1, he'1 v h2]; exact eA u v h1 h2
    · exact hA1 u v h1 h2
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm H₂]; exact hA1 v u h2 h1
    · constructor
      · intro h; exact (pb_no_level I₁.tree hjD h h1 h2).elim
      · intro h
        have g1 := hD' u hu; rw [h1] at g1
        have g2 := hD' v hv; rw [h2] at g2
        exact (pb_no_level I₂.tree hjD h g1 g2).elim
  · -- the window
    intro i hi hic
    rcases (by omega : (i - c) + (c - i) ≤ j ∨ (i - c) + (c - i) = j + 1) with h | h
    · rw [he'1 _ (by rw [I₁.dist i hi]; exact_mod_cast h)]; exact eP i hi h
    · have hl : H₁.edist x₁ (pos₁ i) = ((j + 1 : ℕ) : ℕ∞) := by rw [I₁.dist i hi, h]
      rw [he'2 _ hl]
      refine (hσ (par (pos₁ i)) (hpar _ hl).2).2.2 i (mem_filter.2 ⟨by simp; omega, ?_⟩)
      exact (hnew _ hl).1

/-- **ISO.** Two regular tree balls with geodesic windows are isomorphic up to radius `r ≤ D`,
window to window. -/
theorem pb_iso (I₁ : PBInst H₁ x₁ d D c pos₁) (I₂ : PBInst H₂ x₂ d D c pos₂) :
    ∀ r : ℕ, r ≤ D → ∃ e, PBIso H₁ H₂ x₁ x₂ c pos₁ pos₂ r e := by
  intro r
  induction r with
  | zero => intro _; exact ⟨_, pb_iso_zero I₁ I₂⟩
  | succ j ih =>
    intro hj
    obtain ⟨e, he⟩ := ih (by omega)
    exact pb_iso_succ I₁ I₂ hj he

end CritFPTAS.SCClkSib.SM.PB
