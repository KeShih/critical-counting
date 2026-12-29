import CritFPTAS.BinMatBasic
import Mathlib.Data.Int.Order.Basic

/-!
# Lemma 4: gaps are controlled by rank

`intersection.md` §3, Lemma 4. Let `A` have the off-diagonal entries of the matrix (8):
`A i j = 1{π i < π j}` for `i < j`, symmetric. For a gap `i` (`|π i - π (i+1)| > 1`) the sum of rows
`i, i+1`, read in the order of positions `π j`, vanishes strictly below `lo = min (π i, π (i+1))`
and is one at `lo + 1` (strictly between the two positions). So its leading position is `lo` or
`lo + 1`. Each position is `lo` for at most two indices, so each leading position is shared by at
most four gaps; one gap per leading position gives an echelon family of vectors in the row space of
`A`. Hence `#gaps ≤ 4 rank A`.
-/

namespace CritFPTAS.BinMat

open Matrix Finset

/-- A family with distinct leading positions (in the order `π`) is independent. -/
private lemma echelon_linInd {k : ℕ} (π : Equiv.Perm (Fin k)) (S : Finset ℕ)
    (w : S → Fin k → ZMod 2)
    (hlead : ∀ p : S, ∃ j, (π j : ℕ) = p ∧ w p j = 1)
    (hzero : ∀ p : S, ∀ j, (π j : ℕ) < p → w p j = 0) :
    LinearIndependent (ZMod 2) w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ n, ∀ p : S, (p : ℕ) = n → g p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      obtain ⟨j, hj, hwj⟩ := hlead p
      have := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Finset.sum_eq_single p] at this
      · rw [hwj, mul_one] at this; exact this
      · intro q _ hqp
        rcases lt_trichotomy (q : ℕ) (p : ℕ) with hlt | heq | hgt
        · rw [ih q (by omega) q rfl, zero_mul]
        · exact absurd (Subtype.ext heq) hqp
        · rw [hzero q j (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
  exact fun p => key _ p rfl

theorem gaps_le_rank (k : ℕ) (π : Equiv.Perm (Fin k)) (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (hA : ∀ i j, i ≠ j → A i j =
      if i < j then (if π i < π j then 1 else 0) else (if π j < π i then 1 else 0)) :
    (univ.filter (fun i : Fin k => ∃ h : i.val + 1 < k,
      1 < Int.natAbs ((π i : ℕ) - (π ⟨i.val + 1, h⟩ : ℕ) : ℤ))).card ≤ 4 * A.rank := by
  classical
  set G := (univ.filter (fun i : Fin k => ∃ h : i.val + 1 < k,
      1 < Int.natAbs ((π i : ℕ) - (π ⟨i.val + 1, h⟩ : ℕ) : ℤ))) with hG
  have hZ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let nx : Fin k → Fin k := fun i => if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else i
  have hnx : ∀ i ∈ G, (nx i).val = i.val + 1 := by
    intro i hi
    obtain ⟨h, -⟩ := (Finset.mem_filter.mp hi).2
    simp only [nx, dif_pos h]
  have hgap : ∀ i ∈ G, (π i : ℕ) + 1 < (π (nx i) : ℕ) ∨ (π (nx i) : ℕ) + 1 < (π i : ℕ) := by
    intro i hi
    obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hi).2
    have e : nx i = ⟨i.val + 1, h⟩ := by simp only [nx, dif_pos h]
    rw [e]
    omega
  let r : Fin k → Fin k → ZMod 2 := fun i => A i + A (nx i)
  let lo : Fin k → ℕ := fun i => min (π i : ℕ) (π (nx i) : ℕ)
  let hi : Fin k → ℕ := fun i => max (π i : ℕ) (π (nx i) : ℕ)
  have hlo : ∀ i, lo i < k := fun i => lt_of_le_of_lt (min_le_left _ _) (π i).isLt
  let f : Fin k → ℕ := fun i => if r i (π.symm ⟨lo i, hlo i⟩) = 1 then lo i else lo i + 1
  -- (a) the sum of rows `i, i+1` away from `i, i+1`
  have ha : ∀ i ∈ G, ∀ j, j ≠ i → j ≠ nx i →
      r i j = if lo i < (π j : ℕ) ∧ (π j : ℕ) < hi i then 1 else 0 := by
    intro i hi' j hji hjn
    have h1 := hnx i hi'
    have hpi : (π j : ℕ) ≠ (π i : ℕ) := fun h => hji (π.injective (Fin.ext h))
    have hpn : (π j : ℕ) ≠ (π (nx i) : ℕ) := fun h => hjn (π.injective (Fin.ext h))
    have hji' : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hjn' : j.val ≠ i.val + 1 := fun h => hjn (Fin.ext (h.trans h1.symm))
    simp only [r, Pi.add_apply]
    rw [hA i j (Ne.symm hji), hA (nx i) j (Ne.symm hjn)]
    simp only [Fin.lt_def, h1, lo, hi]
    split_ifs <;> first | decide | omega
  -- positions of `i`, `nx i` are `lo`, `hi`
  have hpos : ∀ i ∈ G, ∀ j, (π j : ℕ) < hi i → lo i < (π j : ℕ) → j ≠ i ∧ j ≠ nx i := by
    intro i hi' j h1 h2
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp only [lo, hi] at h1 h2 <;> omega
  have hpos' : ∀ i ∈ G, ∀ j, (π j : ℕ) < lo i → j ≠ i ∧ j ≠ nx i := by
    intro i hi' j h1
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp only [lo] at h1 <;> omega
  have hlohi : ∀ i ∈ G, lo i + 1 < hi i := by
    intro i hi'; have := hgap i hi'; simp only [lo, hi]; omega
  have hsymm : ∀ j (p : ℕ) (hp : p < k), (π j : ℕ) = p → j = π.symm ⟨p, hp⟩ := by
    intro j p hp h
    rw [Equiv.eq_symm_apply]; exact Fin.ext h
  have hfk : ∀ i ∈ G, f i < k := by
    intro i hi'
    have h1 := hlohi i hi'
    have h3 : hi i < k := max_lt (π _).isLt (π _).isLt
    have h4 : f i ≤ lo i + 1 := by simp only [f]; split_ifs <;> omega
    omega
  -- (c) leading coordinate
  have hc2 : ∀ i ∈ G, ∀ j, (π j : ℕ) = f i → r i j = 1 := by
    intro i hi' j hj
    simp only [f] at hj
    split_ifs at hj with h
    · rw [hsymm j _ (hlo i) hj]; exact h
    · have := hlohi i hi'
      obtain ⟨h1, h2⟩ := hpos i hi' j (by omega) (by omega)
      rw [ha i hi' j h1 h2, if_pos (by omega)]
  have hc3 : ∀ i ∈ G, ∀ j, (π j : ℕ) < f i → r i j = 0 := by
    intro i hi' j hj
    simp only [f] at hj
    by_cases hjl : (π j : ℕ) < lo i
    · obtain ⟨h1, h2⟩ := hpos' i hi' j hjl
      rw [ha i hi' j h1 h2, if_neg (by omega)]
    · split_ifs at hj with h
      · omega
      · rw [hsymm j (lo i) (hlo i) (by omega)]
        rcases hZ (r i (π.symm ⟨lo i, hlo i⟩)) with h' | h'
        · exact h'
        · exact absurd h' h
  -- (d) fibers of `f` on `G` have at most four elements
  have hd : G.card ≤ 4 * (G.image f).card := by
    apply Finset.card_le_mul_card_image
    intro p hp
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hp
    have hpk := hfk i0 hi0
    set p := f i0 with hp_def
    let prev : Fin k → Fin k := fun j => ⟨j.val - 1, by omega⟩
    have hsub : G.filter (fun x => f x = p) ⊆
        {π.symm ⟨p, hpk⟩, π.symm ⟨p - 1, by omega⟩,
          prev (π.symm ⟨p, hpk⟩), prev (π.symm ⟨p - 1, by omega⟩)} := by
      intro x hx
      obtain ⟨hxG, hfx⟩ := Finset.mem_filter.mp hx
      have hfl : f x = lo x ∨ f x = lo x + 1 := by
        simp only [f]; split_ifs <;> simp
      have h4 : (π x : ℕ) = p ∨ (π x : ℕ) = p - 1 ∨ (π (nx x) : ℕ) = p ∨
          (π (nx x) : ℕ) = p - 1 := by
        simp only [lo] at hfl; omega
      have hn := hnx x hxG
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h4 with h | h | h | h
      · exact Or.inl (hsymm x p hpk h)
      · exact Or.inr (Or.inl (hsymm x _ _ h))
      · have e := hsymm _ p hpk h
        refine Or.inr (Or.inr (Or.inl (Fin.ext ?_)))
        simp only [prev, ← e]; omega
      · have e := hsymm _ (p - 1) (by omega) h
        refine Or.inr (Or.inr (Or.inr (Fin.ext ?_)))
        simp only [prev, ← e]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_four
  -- (e) one gap per leading position gives an echelon family
  have he : (G.image f).card ≤ A.rank := by
    let S := G.image f
    have hS : ∀ p : S, ∃ i, i ∈ G ∧ f i = p := fun p => by
      simpa using Finset.mem_image.mp p.2
    let ip : S → Fin k := fun p => (hS p).choose
    have hip : ∀ p, ip p ∈ G ∧ f (ip p) = p := fun p => (hS p).choose_spec
    let w : S → Fin k → ZMod 2 := fun p => r (ip p)
    have hind : LinearIndependent (ZMod 2) w := by
      apply echelon_linInd π S w
      · intro p
        have hpk : (p : ℕ) < k := (hip p).2 ▸ hfk _ (hip p).1
        refine ⟨π.symm ⟨p, hpk⟩, by simp, ?_⟩
        exact hc2 _ (hip p).1 _ (by simp [(hip p).2])
      · intro p j hj
        exact hc3 _ (hip p).1 _ (by rw [(hip p).2]; exact hj)
    have := card_le_rank_of_mem_span A w hind (fun p => by
      exact Submodule.add_mem _ (Submodule.subset_span ⟨ip p, rfl⟩)
        (Submodule.subset_span ⟨nx (ip p), rfl⟩))
    simpa using this
  calc G.card ≤ 4 * (G.image f).card := hd
    _ ≤ 4 * A.rank := by gcongr

end CritFPTAS.BinMat
