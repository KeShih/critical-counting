import CriticalCounting.Walks.Prop31.Top.Ident

/-!
# Walks/Prop31/Top/Product: at one scale, the interiors are independent given the endpoints

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4
(`paper/critical-counting-walks.tex`, l. 355, 377):

> At a fixed scale, conditional on the endpoints of the intervals, their interiors are
> independent. … For disjoint interiors the Markov property gives conditional independence given
> the exterior.

## Formalization

For a set `S` of intervals with pairwise disjoint letter blocks `[lo i, hi i)` (`Disj`), e.g. one
scale (`scale_disj`):

* `relS S w v`: `v` agrees with `w` outside the blocks of `S` and has the same states at the right
  ends `hi i`, `i ∈ S`;
* `relS_iff` (**product structure**): `relS S w v` iff `v` agrees with `w` outside the blocks and,
  for every `i ∈ S` separately, the block of `v` placed into `w` is admissible for `E_i`
  (`rel (lo i) (hi i) w (sw w v (lo i) (hi i))`); admissibility of a block depends on `w` only
  through the states at `lo i` and `hi i` (`rel_sw_iff`).  So the class of `w` is the product over
  `i ∈ S` of the admissible blocks: given the endpoint states, the blocks are independent and
  uniform on their admissible sets;
* `act_prod_eq_avg_relS`: `∏_{i ∈ S} E_i h = avg (relS S) h` for **every** `h` (not only functions
  of the darts): the product of the projections resamples all blocks of `S` simultaneously.

Hence the one-scale component `∏_{I ∈ B}(1 − E_I) ∏_{I ∈ 𝓘_m \ B} E_I g` is the Hoeffding (ANOVA)
component, for the coordinate set `B`, of `g` viewed as a function of the independent blocks
given the boundary (`CommFam.act_prod_one_sub`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset
open scoped IsMulCommutative

/-- Pairwise disjoint letter blocks. -/
def Disj {ι : Type*} (lo hi : ι → ℕ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i

/-- The position `k` lies in no block of `S`. -/
def Out {ι : Type*} (lo hi : ι → ℕ) (S : Finset ι) (k : ℕ) : Prop :=
  ∀ i ∈ S, ¬ (lo i ≤ k ∧ k < hi i)

/-- The intervals of one scale have disjoint blocks. -/
lemma scale_disj (t m : ℕ) : Disj (lo t) (hi t) (scale t m) := by
  intro i hi' j hj hij
  simp only [scale, mem_filter] at hi' hj
  obtain ⟨m1, k1⟩ := i
  obtain ⟨m2, k2⟩ := j
  simp only at hi' hj
  obtain rfl := hi'.2
  obtain rfl := hj.2
  have hk : k1 ≠ k2 := fun h => hij (by rw [h])
  unfold lo hi
  simp only
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · left
    exact min_le_min_right _ (Nat.mul_le_mul_right _ h)
  · right
    exact min_le_min_right _ (Nat.mul_le_mul_right _ h)

namespace Driven

variable {α β ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq ι] {t : ℕ}
  (D : Driven α β t) {lo hi : ι → ℕ}

/-- Simultaneous resampling of the blocks of `S` given the states at their right ends. -/
def relS (lo hi : ι → ℕ) (S : Finset ι) (w v : Fin t → α) : Prop :=
  (∀ k : Fin t, Out lo hi S k → v k = w k) ∧ ∀ i ∈ S, D.X v (hi i) = D.X w (hi i)

instance (S : Finset ι) : DecidableRel (D.relS lo hi S) := fun w v => by
  unfold relS Out; infer_instance

lemma relS_equiv (S : Finset ι) : Equivalence (D.relS lo hi S) where
  refl _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  symm h := ⟨fun k hk => (h.1 k hk).symm, fun i hi => (h.2 i hi).symm⟩
  trans h h' := ⟨fun k hk => (h'.1 k hk).trans (h.1 k hk), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩

/-- States outside the interiors are preserved by block changes that preserve each block's right
end whenever they preserve its left end (the Markov property along the blocks). -/
theorem X_blocks {S : Finset ι} (hS : Disj lo hi S) {w v : Fin t → α}
    (hout : ∀ k : Fin t, Out lo hi S k → v k = w k)
    (hblk : ∀ i ∈ S, D.X v (lo i) = D.X w (lo i) → D.X v (hi i) = D.X w (hi i)) :
    ∀ j, (∀ i ∈ S, ¬ (lo i < j ∧ j < hi i)) → D.X v j = D.X w j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases hT : (S.filter fun i => lo i < hi i ∧ hi i ≤ j).Nonempty
  · obtain ⟨i, hiT, hmax⟩ := (S.filter fun i => lo i < hi i ∧ hi i ≤ j).exists_max_image hi hT
    rw [mem_filter] at hiT
    obtain ⟨hiS, hlt, hle'⟩ := hiT
    have hlo_out : ∀ i' ∈ S, ¬ (lo i' < lo i ∧ lo i < hi i') := by
      intro i' hi' h
      by_cases hii : i' = i
      · subst hii; omega
      · rcases hS i hiS i' hi' (Ne.symm hii) with h1 | h1 <;> omega
    have hXhi := hblk i hiS (ih (lo i) (by omega) hlo_out)
    refine D.step (hi i) j v w hle' hXhi fun k hk1 hk2 => hout k fun i' hi' h => ?_
    by_cases hj' : hi i' ≤ j
    · have := hmax i' (mem_filter.2 ⟨hi', by omega, hj'⟩); omega
    · exact hj i' hi' ⟨by omega, by omega⟩
  · refine D.X_of_lt fun k hk => hout k fun i' hi' h => ?_
    by_cases hj' : hi i' ≤ j
    · exact hT ⟨i', mem_filter.2 ⟨hi', by omega, hj'⟩⟩
    · exact hj i' hi' ⟨by omega, by omega⟩

lemma not_interior_of_disj {S : Finset ι} (hle : ∀ i, lo i ≤ hi i) (hS : Disj lo hi S)
    {J : ι} (hJ : J ∈ S) : ∀ i ∈ S, ¬ (lo i < lo J ∧ lo J < hi i) ∧ ¬ (lo i < hi J ∧ hi J < hi i) := by
  intro i hi'
  by_cases hiJ : i = J
  · subst hiJ; omega
  · have := hle i; have := hle J
    rcases hS i hi' J hJ hiJ with h | h <;> omega

lemma X_of_relS {S : Finset ι} (hS : Disj lo hi S) {w v : Fin t → α} (h : D.relS lo hi S w v) :
    ∀ j, (∀ i ∈ S, ¬ (lo i < j ∧ j < hi i)) → D.X v j = D.X w j :=
  D.X_blocks hS h.1 fun i hi _ => h.2 i hi

/-- **Product structure of the classes.** -/
theorem relS_iff (hle : ∀ i, lo i ≤ hi i) {S : Finset ι} (hS : Disj lo hi S)
    (w v : Fin t → α) : D.relS lo hi S w v ↔ (∀ k : Fin t, Out lo hi S k → v k = w k) ∧
      ∀ i ∈ S, D.rel (lo i) (hi i) w (sw w v (lo i) (hi i)) := by
  -- the state at `hi i` of `w` with the block of `v`, given equal states at `lo i`
  have key : ∀ i, D.X v (lo i) = D.X w (lo i) →
      D.X (sw w v (lo i) (hi i)) (hi i) = D.X v (hi i) := by
    intro i hlo
    refine D.step (lo i) (hi i) _ _ (hle i) ?_ fun k hk1 hk2 => ?_
    · rw [hlo]; exact D.X_of_lt fun k hk => by simp only [sw]; rw [if_neg (by omega)]
    · simp only [sw]; rw [if_pos ⟨hk1, hk2⟩]
  constructor
  · intro h
    refine ⟨h.1, fun i hi' => ⟨fun k hk => by simp only [sw]; rw [if_neg hk], ?_⟩⟩
    have hlo := D.X_of_relS hS h (lo i) fun i' hi'' => (not_interior_of_disj hle hS hi' i' hi'').1
    rw [key i hlo, h.2 i hi']
  · rintro ⟨hout, hblk⟩
    refine ⟨hout, fun i hi' => ?_⟩
    refine D.X_blocks hS hout (fun i hi'' hlo => ?_) (hi i)
      fun i' hi''' => (not_interior_of_disj hle hS hi' i' hi''').2
    rw [← key i hlo, (hblk i hi'').2]

/-- Admissibility of a block depends on `w` only through the states at its ends. -/
lemma rel_sw_iff {a b : ℕ} (hab : a ≤ b) {w w' σ : Fin t → α} (ha : D.X w a = D.X w' a)
    (hb : D.X w b = D.X w' b) :
    D.rel a b w (sw w σ a b) ↔ D.rel a b w' (sw w' σ a b) := by
  have e : D.X (sw w σ a b) b = D.X (sw w' σ a b) b := by
    refine D.step a b _ _ hab ?_ fun k hk1 hk2 => by simp only [sw]; rw [if_pos ⟨hk1, hk2⟩,
      if_pos ⟨hk1, hk2⟩]
    rw [D.X_of_lt (w := sw w σ a b) (v := w) fun k hk => by
        simp only [sw]; rw [if_neg (by omega)], ha]
    exact D.X_of_lt fun k hk => by simp only [sw]; rw [if_neg (by omega)]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨fun k hk => by simp only [sw]; rw [if_neg hk], by rw [← e, h, hb]⟩
  · rintro ⟨_, h⟩
    exact ⟨fun k hk => by simp only [sw]; rw [if_neg hk], by rw [e, h, hb]⟩

lemma rel_le_relS (hle : ∀ i, lo i ≤ hi i) {S : Finset ι} (hS : Disj lo hi S) {J : ι} (hJ : J ∈ S) {w v : Fin t → α}
    (h : D.rel (lo J) (hi J) w v) : D.relS lo hi S w v := by
  refine ⟨fun k hk => h.1 k (hk J hJ), fun i hi' => D.X_of_rel h ?_⟩
  have := (not_interior_of_disj hle hS hJ i hi')
  by_cases hiJ : i = J
  · subst hiJ; right; exact le_rfl
  · have := hle i
    rcases hS i hi' J hJ hiJ with h1 | h1 <;> omega

/-- **The product of the projections of disjoint blocks resamples all blocks at once.** -/
theorem act_prod_eq_avg_relS (hle : ∀ i, lo i ≤ hi i)
    (hlam : ∀ i j, Lam (lo i) (hi i) (lo j) (hi j)) (S : Finset ι) (hS : Disj lo hi S)
    (h : (Fin t → α) → ℂ) :
    (D.fam lo hi hle hlam).act (∏ i ∈ S, (D.fam lo hi hle hlam).el i) h
      = avg (D.relS lo hi S) h := by
  set F := D.fam lo hi hle hlam with hF
  induction S using Finset.induction_on generalizing h with
  | empty =>
    simp only [prod_empty, CommFam.act_one]
    refine (avg_of_inv (D.relS_equiv _) fun w v hwv => ?_).symm
    have : v = w := funext fun k => hwv.1 k fun i hi => absurd hi (Finset.notMem_empty i)
    rw [this]
  | insert J S hJS ih =>
    have hS' : Disj lo hi S := fun i hi j hj hij =>
      hS i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hJ : J ∈ insert J S := mem_insert_self _ _
    -- the two forms of the product
    have e1 : F.act (∏ i ∈ insert J S, F.el i) h = D.E (lo J) (hi J) (avg (D.relS lo hi S) h) := by
      rw [prod_insert hJS, CommFam.act_mul, CommFam.act_el, ih hS']
      rfl
    have e2 : F.act (∏ i ∈ insert J S, F.el i) h = avg (D.relS lo hi S) (D.E (lo J) (hi J) h) := by
      rw [prod_insert hJS, mul_comm, CommFam.act_mul, CommFam.act_el, ih hS']
      rfl
    have hmono : ∀ w v, D.relS lo hi S w v → D.relS lo hi (insert J S) w v := by
      intro w v hwv
      refine ⟨fun k hk => hwv.1 k fun i hiS => hk i (mem_insert_of_mem hiS), fun i hiS => ?_⟩
      rcases mem_insert.1 hiS with rfl | hiS
      · exact D.X_of_relS hS' hwv (hi i) fun i' hi' =>
          (not_interior_of_disj hle hS (mem_insert_self i S) i' (mem_insert_of_mem hi')).2
      · exact hwv.2 i hiS
    apply avg_char (D.relS_equiv _)
    · -- invariance
      intro w v hwv
      set x := sw w v (lo J) (hi J) with hx
      have hlo : D.X v (lo J) = D.X w (lo J) := D.X_of_relS hS hwv (lo J) fun i hiS =>
        (not_interior_of_disj hle hS hJ i hiS).1
      have hwx : D.rel (lo J) (hi J) w x := by
        refine ⟨fun k hk => by simp only [hx, sw]; rw [if_neg hk], ?_⟩
        rw [← hwv.2 J hJ]
        refine D.step (lo J) (hi J) _ _ (hle J) ?_ fun k hk1 hk2 => by
          simp only [hx, sw]; rw [if_pos ⟨hk1, hk2⟩]
        rw [hlo]; exact D.X_of_lt fun k hk => by simp only [hx, sw]; rw [if_neg (by omega)]
      have hxv : D.relS lo hi S x v := by
        refine ⟨fun k hk => ?_, fun i hiS => ?_⟩
        · simp only [hx, sw]
          split_ifs with hkJ
          · rfl
          · exact hwv.1 k fun i hiS' => by
              rcases mem_insert.1 hiS' with rfl | hiS'
              · exact hkJ
              · exact hk i hiS'
        · rw [hwv.2 i (mem_insert_of_mem hiS), D.X_of_rel hwx]
          have := (not_interior_of_disj hle hS (mem_insert_of_mem hiS) J hJ)
          have := hle i
          rcases hS i (mem_insert_of_mem hiS) J hJ (fun h => hJS (h ▸ hiS)) with h1 | h1 <;> omega
      calc F.act (∏ i ∈ insert J S, F.el i) h v
          = avg (D.relS lo hi S) (D.E (lo J) (hi J) h) v := by rw [e2]
        _ = avg (D.relS lo hi S) (D.E (lo J) (hi J) h) x :=
          (avg_eq_of_rel (D.relS_equiv S) _ hxv).symm
        _ = F.act (∏ i ∈ insert J S, F.el i) h x := by rw [e2]
        _ = avg (D.rel (lo J) (hi J)) (avg (D.relS lo hi S) h) x := by rw [e1]; rfl
        _ = avg (D.rel (lo J) (hi J)) (avg (D.relS lo hi S) h) w :=
          (avg_eq_of_rel (D.rel_equiv _ _) _ hwx).symm
        _ = F.act (∏ i ∈ insert J S, F.el i) h w := by rw [e1]; rfl
    · -- integrals against invariant test functions
      intro k hk
      have hkJ : avg (D.rel (lo J) (hi J)) k = k := avg_of_inv (D.rel_equiv _ _)
        fun w v hwv => hk w v (D.rel_le_relS hle hS hJ hwv)
      have hkS : avg (D.relS lo hi S) k = k := avg_of_inv (D.relS_equiv _)
        fun w v hwv => hk w v (hmono w v hwv)
      rw [e1]
      calc ∑ w, k w * avg (D.rel (lo J) (hi J)) (avg (D.relS lo hi S) h) w
          = ∑ w, avg (D.rel (lo J) (hi J)) k w * avg (D.relS lo hi S) h w :=
            (sum_avg_mul (D.rel_equiv _ _) k _).symm
        _ = ∑ w, k w * avg (D.relS lo hi S) h w := by rw [hkJ]
        _ = ∑ w, avg (D.relS lo hi S) k w * h w := (sum_avg_mul (D.relS_equiv _) k h).symm
        _ = ∑ w, k w * h w := by rw [hkS]

end Driven

lemma Disj.mono {ι : Type*} {lo hi : ι → ℕ} {S T : Finset ι} (h : Disj lo hi S) (hTS : T ⊆ S) :
    Disj lo hi T := fun i hi' j hj hij => h i (hTS hi') j (hTS hj) hij

section Readout

open CriticalCounting CriticalCounting.Walks.HardCore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- The one-scale component as a Hoeffding component for the independent blocks: for every `g`,
`∏_{I ∈ B}(1 − E_I) ∏_{I ∈ 𝓘_m \ B} E_I g = ∑_{C ⊆ B} (−1)^{|C|} E[g | resample the blocks of
C ∪ (𝓘_m \ B) given their end states]`. -/
theorem act_comp_scale_eq (t m : ℕ) {B : Finset (ℕ × ℕ)} (hB : B ⊆ scale t m)
    (g : Word d t → ℂ) :
    (famT P st t).act ((famT P st t).comp (scale t m) B) g
      = ∑ C ∈ B.powerset, ((-1 : ℂ) ^ #C) •
          avg ((nomChain P st t).relS (lo t) (hi t) (C ∪ (scale t m \ B))) g := by
  unfold CommFam.comp
  rw [CommFam.act_prod_one_sub]
  refine sum_congr rfl fun C hC => ?_
  have hdis : Disjoint C (scale t m \ B) := by
    rw [disjoint_left]
    intro x hxC hxJ
    exact (mem_sdiff.1 hxJ).2 (mem_powerset.1 hC hxC)
  have hsub : C ∪ (scale t m \ B) ⊆ scale t m :=
    union_subset ((mem_powerset.1 hC).trans hB) sdiff_subset
  rw [← prod_union hdis]
  congr 1
  exact (nomChain P st t).act_prod_eq_avg_relS (lo_le_hi t) (lam t) _
    ((scale_disj t m).mono hsub) g

end Readout

end CriticalCounting.Walks.Prop31.Top
