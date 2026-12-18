import CriticalCounting.Walks.Prop31.Top.Alg

/-!
# Walks/Prop31/Top/Markov: interval projections of a letter-driven chain and their commutation

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraph "The projections" (`paper/critical-counting-walks.tex`, l. 377):

> For a dyadic interval `I` of at least two steps, let `E_I` integrate out the strict interior
> given all other states under the nominal law. Nested projections commute by the tower property.
> For disjoint interiors the Markov property gives conditional independence given the exterior,
> so these projections commute as well.

## Formalization

A `Driven α β t` is a process `X w j ∈ β` (positions `j : ℕ`) driven by a uniform word
`w : Fin t → α`, with the Markov property in its deterministic form: `X w 0` is constant, and
`X w j` is determined by `X w i` and the letters `w k`, `i ≤ k < j` (`Driven.step`).  The nominal
dart chain is an instance (`Nominal.lean`).

For `a ≤ b`, `rel a b w v` says: `v` agrees with `w` outside the letter block `[a, b)` and
`X v b = X w b`.  `E a b` averages over this class: it resamples the letters of the block
uniformly given the states outside the strict interior `(a, b)` (these are determined by the
letters outside the block and `X b`).  On functions of the states (`DepOn`), `E a b` is the
paper's `E_I` (integrate out the states at the interior given all other states):
`E_eq_condD`.

* `E_mul_E_inner`, `E_mul_E_outer`: nested intervals (tower property).
* `E_comm_disj`: interior-disjoint intervals commute (block swap = conditional independence of
  the two interiors given the exterior, from the Markov property).
* `fam`: a laminar family of intervals gives a `CommFam`.
* `dep_E` (locality): if `h` depends only on the states at `R ∋ a, b`, then `E a b h` depends only
  on the states at `R \ (a, b)`.  `E_fix`: if `R` misses `(a, b)`, `E a b h = h`.

## Deviation

`E a b` is defined by resampling letters (conditioning on the letters outside the block and on
`X b`) rather than by conditioning on the states outside `(a, b)`.  The two agree on all
functions of the states (`E_eq_condD`), and the readout is such a function (`Nominal.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset

/-- A process indexed by positions `j : ℕ`, driven by the letters of a word `w : Fin t → α`:
`X w 0` is constant and `X w j` is determined by `X w i` and the letters in `[i, j)`. -/
structure Driven (α β : Type*) (t : ℕ) where
  X : (Fin t → α) → ℕ → β
  start : ∀ w v, X w 0 = X v 0
  step : ∀ (i j : ℕ) (w v : Fin t → α), i ≤ j → X w i = X v i →
    (∀ k : Fin t, i ≤ k.val → k.val < j → w k = v k) → X w j = X v j

/-- Laminarity of two integer intervals `[a, b]`, `[a', b']`: nested, or interiors disjoint. -/
def Lam (a b a' b' : ℕ) : Prop := (a' ≤ a ∧ b ≤ b') ∨ (a ≤ a' ∧ b' ≤ b) ∨ b ≤ a' ∨ b' ≤ a

namespace Driven

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] {t : ℕ}
  (D : Driven α β t)

/-- `v` agrees with `w` outside the letter block `[a, b)` and has the same state at `b`. -/
def rel (a b : ℕ) (w v : Fin t → α) : Prop :=
  (∀ k : Fin t, ¬ (a ≤ k.val ∧ k.val < b) → v k = w k) ∧ D.X v b = D.X w b

instance (a b : ℕ) : DecidableRel (D.rel a b) := fun w v => by unfold rel; infer_instance

lemma rel_equiv (a b : ℕ) : Equivalence (D.rel a b) where
  refl _ := ⟨fun _ _ => rfl, rfl⟩
  symm h := ⟨fun k hk => (h.1 k hk).symm, h.2.symm⟩
  trans h h' := ⟨fun k hk => (h'.1 k hk).trans (h.1 k hk), h'.2.trans h.2⟩

/-- The interval projection: resample the letters of `[a, b)` given the states outside `(a, b)`. -/
def E (a b : ℕ) : Module.End ℂ ((Fin t → α) → ℂ) := avgL (D.rel a b)

lemma E_apply (a b : ℕ) (g : (Fin t → α) → ℂ) : D.E a b g = avg (D.rel a b) g := rfl

/-- `w` with the letter block `[a, b)` taken from `v`. -/
def sw (w v : Fin t → α) (a b : ℕ) : Fin t → α :=
  fun k => if a ≤ k.val ∧ k.val < b then v k else w k

/-- States that depend only on positions in `R`. -/
def DepOn (R : Set ℕ) (h : (Fin t → α) → ℂ) : Prop :=
  ∀ w v, (∀ j ∈ R, D.X w j = D.X v j) → h w = h v

/-! ### The Markov property -/

lemma X_of_lt {j : ℕ} {w v : Fin t → α} (h : ∀ k : Fin t, k.val < j → w k = v k) :
    D.X w j = D.X v j :=
  D.step 0 j w v (Nat.zero_le _) (D.start w v) (fun k _ hk => h k hk)

lemma X_of_rel {a b : ℕ} {w v : Fin t → α} (h : D.rel a b w v) {j : ℕ} (hj : j ≤ a ∨ b ≤ j) :
    D.X v j = D.X w j := by
  rcases hj with hj | hj
  · exact D.X_of_lt fun k hk => h.1 k fun hk' => by omega
  · exact D.step b j v w hj h.2 fun k hk1 _ => h.1 k fun hk' => by omega

lemma rel_mono {a b a' b' : ℕ} (h1 : a' ≤ a) (h2 : b ≤ b') {w v : Fin t → α}
    (h : D.rel a b w v) : D.rel a' b' w v :=
  ⟨fun k hk => h.1 k fun hk' => hk ⟨by omega, by omega⟩, D.X_of_rel h (Or.inr h2)⟩

/-! ### Nested intervals -/

/-- Inner after outer: `E_I E_J = E_J` for `I ⊆ J`. -/
theorem E_mul_E_inner {a b a' b' : ℕ} (h1 : a' ≤ a) (h2 : b ≤ b') :
    D.E a b * D.E a' b' = D.E a' b' := by
  apply LinearMap.ext; intro g
  rw [Module.End.mul_apply]
  exact avg_fine (D.rel_equiv a b) (D.rel_equiv a' b') (fun _ _ h => D.rel_mono h1 h2 h) g

/-- Outer after inner: `E_J E_I = E_J` for `I ⊆ J` (tower property). -/
theorem E_mul_E_outer {a b a' b' : ℕ} (h1 : a' ≤ a) (h2 : b ≤ b') :
    D.E a' b' * D.E a b = D.E a' b' := by
  apply LinearMap.ext; intro g
  rw [Module.End.mul_apply]
  exact avg_tower (D.rel_equiv a b) (D.rel_equiv a' b') (fun _ _ h => D.rel_mono h1 h2 h) g

/-! ### Interior-disjoint intervals -/

section Disj

variable {a b a' b' : ℕ}

lemma sw_sw (hdis : b ≤ a' ∨ b' ≤ a) {y z u : Fin t → α} (hu : D.rel a' b' z u) :
    sw (sw u y a b) z a b = u := by
  funext k
  simp only [sw]
  by_cases hk : a ≤ k.val ∧ k.val < b
  · rw [if_pos hk]
    exact (hu.1 k fun hk' => by omega).symm
  · rw [if_neg hk, if_neg hk]

lemma rel_sw (hab : a ≤ b) (hab' : a' ≤ b') (hdis : b ≤ a' ∨ b' ≤ a) {w v u : Fin t → α}
    (hv : D.rel a b w v) (hu : D.rel a' b' w u) : D.rel a' b' v (sw u v a b) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · simp only [sw]
    split_ifs with hk'
    · rfl
    · rw [hu.1 k hk, hv.1 k hk']
  · rcases hdis with hdis | hdis
    · -- `b ≤ a'`
      have e1 : D.X (sw u v a b) a = D.X v a := by
        rw [D.X_of_rel hv (Or.inl le_rfl)]
        exact D.X_of_lt fun k hk => by
          simp only [sw]; rw [if_neg (by omega)]; exact hu.1 k fun hk' => by omega
      have e2 : D.X (sw u v a b) b = D.X v b :=
        D.step a b _ _ hab e1 fun k hk1 hk2 => by simp only [sw]; rw [if_pos ⟨hk1, hk2⟩]
      have e3 : D.X u b = D.X w b := D.X_of_lt fun k hk => hu.1 k fun hk' => by omega
      have e4 : D.X (sw u v a b) b' = D.X u b' :=
        D.step b b' _ _ (by omega) (by rw [e2, e3, hv.2]) fun k hk1 _ => by
          simp only [sw]; rw [if_neg (by omega)]
      rw [e4, hu.2, D.X_of_rel hv (Or.inr (by omega))]
    · -- `b' ≤ a`
      have e4 : D.X (sw u v a b) b' = D.X u b' :=
        D.X_of_lt fun k hk => by simp only [sw]; rw [if_neg (by omega)]
      rw [e4, hu.2, D.X_of_rel hv (Or.inl hdis)]

lemma sw_comm (hdis : b ≤ a' ∨ b' ≤ a) {w v u : Fin t → α} (hv : D.rel a b w v)
    (hu : D.rel a' b' w u) : sw u v a b = sw v u a' b' := by
  funext k
  simp only [sw]
  by_cases hk : a ≤ k.val ∧ k.val < b
  · rw [if_pos hk, if_neg (by omega)]
  · rw [if_neg hk]
    by_cases hk' : a' ≤ k.val ∧ k.val < b'
    · rw [if_pos hk']
    · rw [if_neg hk', hu.1 k hk', hv.1 k hk]

/-- Moving the block of `v` into the `J`-classes: the `J`-class of `v` is the `J`-class of `w`
with the `I`-block replaced (a bijection). -/
lemma sum_cls_sw (hab : a ≤ b) (hab' : a' ≤ b') (hdis : b ≤ a' ∨ b' ≤ a) {w v : Fin t → α}
    (hv : D.rel a b w v) (g : (Fin t → α) → ℂ) :
    ∑ u ∈ cls (D.rel a' b') v, g u = ∑ u ∈ cls (D.rel a' b') w, g (sw u v a b) := by
  have hv' : D.rel a b v w := (D.rel_equiv a b).symm hv
  refine sum_nbij' (fun u => sw u w a b) (fun u => sw u v a b) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_cls] at hu ⊢
    exact D.rel_sw hab hab' hdis hv' hu
  · intro u hu
    simp only [mem_cls] at hu ⊢
    exact D.rel_sw hab hab' hdis hv hu
  · intro u hu
    simp only [mem_cls] at hu
    exact D.sw_sw hdis hu
  · intro u hu
    simp only [mem_cls] at hu
    exact D.sw_sw hdis hu
  · intro u hu
    simp only [mem_cls] at hu
    rw [D.sw_sw hdis hu]

lemma card_cls_sw (hab : a ≤ b) (hab' : a' ≤ b') (hdis : b ≤ a' ∨ b' ≤ a) {w v : Fin t → α}
    (hv : D.rel a b w v) : #(cls (D.rel a' b') v) = #(cls (D.rel a' b') w) := by
  have h := D.sum_cls_sw hab hab' hdis hv (fun _ => (1 : ℂ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The double average for interior-disjoint intervals. -/
lemma E_E_apply (hab : a ≤ b) (hab' : a' ≤ b') (hdis : b ≤ a' ∨ b' ≤ a)
    (g : (Fin t → α) → ℂ) (w : Fin t → α) :
    D.E a b (D.E a' b' g) w = (∑ v ∈ cls (D.rel a b) w, ∑ u ∈ cls (D.rel a' b') w,
      g (sw u v a b)) / ((#(cls (D.rel a b) w) : ℂ) * #(cls (D.rel a' b') w)) := by
  show (∑ v ∈ cls (D.rel a b) w, (∑ u ∈ cls (D.rel a' b') v, g u) /
      (#(cls (D.rel a' b') v) : ℂ)) / (#(cls (D.rel a b) w) : ℂ) = _
  have key : ∀ v ∈ cls (D.rel a b) w, (∑ u ∈ cls (D.rel a' b') v, g u) /
      (#(cls (D.rel a' b') v) : ℂ) = (∑ u ∈ cls (D.rel a' b') w, g (sw u v a b)) /
      (#(cls (D.rel a' b') w) : ℂ) := by
    intro v hv
    rw [mem_cls] at hv
    rw [D.sum_cls_sw hab hab' hdis hv, D.card_cls_sw hab hab' hdis hv]
  rw [sum_congr rfl key, ← sum_div, div_div, mul_comm (#(cls (D.rel a' b') w) : ℂ)]

/-- Interior-disjoint interval projections commute. -/
theorem E_comm_disj (hab : a ≤ b) (hab' : a' ≤ b') (hdis : b ≤ a' ∨ b' ≤ a) :
    D.E a b * D.E a' b' = D.E a' b' * D.E a b := by
  apply LinearMap.ext; intro g
  funext w
  rw [Module.End.mul_apply, Module.End.mul_apply, D.E_E_apply hab hab' hdis,
    D.E_E_apply hab' hab hdis.symm, mul_comm, sum_comm]
  congr 1
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [mem_cls] at hu hv
  rw [D.sw_comm hdis hv hu]

end Disj

/-- Laminar interval projections commute. -/
theorem E_comm {a b a' b' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b') (hlam : Lam a b a' b') :
    D.E a b * D.E a' b' = D.E a' b' * D.E a b := by
  rcases hlam with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · rw [D.E_mul_E_inner h1 h2, D.E_mul_E_outer h1 h2]
  · rw [D.E_mul_E_inner h1 h2, D.E_mul_E_outer h1 h2]
  · exact D.E_comm_disj hab hab' (Or.inl h)
  · exact D.E_comm_disj hab hab' (Or.inr h)

/-- A laminar family of intervals gives a commuting family of projections. -/
def fam {ι : Type*} (lo hi : ι → ℕ) (hle : ∀ i, lo i ≤ hi i)
    (hlam : ∀ i j, Lam (lo i) (hi i) (lo j) (hi j)) : CommFam ι (Fin t → α) where
  e i := D.E (lo i) (hi i)
  comm i j := D.E_comm (hle i) (hle j) (hlam i j)
  idem i := by
    apply LinearMap.ext; intro g
    rw [Module.End.mul_apply]
    exact avg_avg (D.rel_equiv _ _) g
  sa i := fun f g => ip_avg (D.rel_equiv _ _) f g
  bd i f M hf w := norm_avg_le (D.rel_equiv _ _) hf w

/-! ### Locality -/

section Local

variable {a b : ℕ}

lemma DepOn.mono {D : Driven α β t} {R S : Set ℕ} {h : (Fin t → α) → ℂ} (hR : D.DepOn R h)
    (hRS : R ⊆ S) : D.DepOn S h := fun w v hwv => hR w v fun j hj => hwv j (hRS hj)

lemma DepOn.sub {D : Driven α β t} {R : Set ℕ} {f g : (Fin t → α) → ℂ} (hf : D.DepOn R f)
    (hg : D.DepOn R g) : D.DepOn R (f - g) := fun w v hwv => by
  simp only [Pi.sub_apply]; rw [hf w v hwv, hg w v hwv]

lemma DepOn.zero (R : Set ℕ) : D.DepOn R (0 : (Fin t → α) → ℂ) := fun _ _ _ => rfl

/-- `w'` with the block of `v` stays in the class of `w'` when `w, w'` agree at `a` and `b`. -/
lemma X_sw_a {w w' v : Fin t → α} (hA : D.X w a = D.X w' a) (hv : D.rel a b w v) :
    D.X (sw w' v a b) a = D.X v a := by
  rw [D.X_of_rel hv (Or.inl le_rfl), hA]
  exact D.X_of_lt fun k hk => by simp only [sw]; rw [if_neg (by omega)]

lemma X_sw_b (hab : a ≤ b) {w w' v : Fin t → α} (hA : D.X w a = D.X w' a)
    (hB : D.X w b = D.X w' b) (hv : D.rel a b w v) : D.X (sw w' v a b) b = D.X w' b := by
  rw [← hB, ← hv.2]
  exact D.step a b _ _ hab (D.X_sw_a hA hv) fun k hk1 hk2 => by
    simp only [sw]; rw [if_pos ⟨hk1, hk2⟩]

lemma rel_sw_ext (hab : a ≤ b) {w w' v : Fin t → α} (hA : D.X w a = D.X w' a)
    (hB : D.X w b = D.X w' b) (hv : D.rel a b w v) : D.rel a b w' (sw w' v a b) :=
  ⟨fun k hk => by simp only [sw]; rw [if_neg hk], D.X_sw_b hab hA hB hv⟩

lemma sw_sw_ext {w y v : Fin t → α} (hv : D.rel a b w v) : sw w (sw y v a b) a b = v := by
  funext k
  simp only [sw]
  by_cases hk : a ≤ k.val ∧ k.val < b
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk]; exact (hv.1 k hk).symm

/-- **Locality** (Markov property): if `h` depends only on the states at `R ∋ a, b`, then
`E a b h` depends only on the states at `R \ (a, b)`. -/
theorem dep_E (hab : a ≤ b) {R : Set ℕ} {h : (Fin t → α) → ℂ} (hR : D.DepOn R h)
    (ha : a ∈ R) (hb : b ∈ R) : D.DepOn (R \ Set.Ioo a b) (D.E a b h) := by
  intro w w' hww'
  have hA : D.X w a = D.X w' a := hww' a ⟨ha, fun h => lt_irrefl _ h.1⟩
  have hB : D.X w b = D.X w' b := hww' b ⟨hb, fun h => lt_irrefl _ h.2⟩
  have key : ∀ {w w' : Fin t → α}, D.X w a = D.X w' a → D.X w b = D.X w' b →
      (∀ j ∈ R \ Set.Ioo a b, D.X w j = D.X w' j) →
      ∀ v, D.rel a b w v → h v = h (sw w' v a b) := by
    intro w w' hA hB hww' v hv
    apply hR
    intro j hj
    rcases Nat.lt_or_ge a j with haj | haj
    · rcases Nat.lt_or_ge j b with hjb | hjb
      · -- interior position: both follow the block of `v` from the same state at `a`
        exact D.step a j _ _ haj.le (D.X_sw_a hA hv).symm fun k hk1 hk2 => by
          simp only [sw]; rw [if_pos ⟨hk1, by omega⟩]
      · rw [D.X_of_rel hv (Or.inr hjb), hww' j ⟨hj, fun h => absurd h.2 (by omega)⟩]
        exact D.step b j _ _ hjb (D.X_sw_b hab hA hB hv).symm fun k hk1 _ => by
          simp only [sw]; rw [if_neg (by omega)]
    · rw [D.X_of_rel hv (Or.inl haj), hww' j ⟨hj, fun h => absurd h.1 (by omega)⟩]
      exact D.X_of_lt fun k hk => by simp only [sw]; rw [if_neg (by omega)]
  simp only [E_apply, avg]
  have hcard : #(cls (D.rel a b) w) = #(cls (D.rel a b) w') := by
    refine card_nbij' (fun v => sw w' v a b) (fun v => sw w v a b) ?_ ?_ ?_ ?_
    · intro v hv; simp only [mem_coe, mem_cls] at hv ⊢; exact D.rel_sw_ext hab hA hB hv
    · intro v hv; simp only [mem_coe, mem_cls] at hv ⊢; exact D.rel_sw_ext hab hA.symm hB.symm hv
    · intro v hv; simp only [mem_coe, mem_cls] at hv; exact D.sw_sw_ext hv
    · intro v hv; simp only [mem_coe, mem_cls] at hv; exact D.sw_sw_ext hv
  rw [hcard]
  congr 1
  refine sum_nbij' (fun v => sw w' v a b) (fun v => sw w v a b) ?_ ?_ ?_ ?_ ?_
  · intro v hv; simp only [mem_cls] at hv ⊢; exact D.rel_sw_ext hab hA hB hv
  · intro v hv; simp only [mem_cls] at hv ⊢; exact D.rel_sw_ext hab hA.symm hB.symm hv
  · intro v hv; simp only [mem_cls] at hv; exact D.sw_sw_ext hv
  · intro v hv; simp only [mem_cls] at hv; exact D.sw_sw_ext hv
  · intro v hv; simp only [mem_cls] at hv; exact key hA hB hww' v hv

/-- If `h` depends only on states outside `(a, b)`, then `E a b h = h`. -/
theorem E_fix {R : Set ℕ} {h : (Fin t → α) → ℂ} (hR : D.DepOn R h)
    (hdis : ∀ j ∈ R, j ≤ a ∨ b ≤ j) : D.E a b h = h :=
  avg_of_inv (D.rel_equiv a b) fun w v hwv => hR v w fun j hj => D.X_of_rel hwv (hdis j hj)

end Local

/-! ### Agreement with conditioning on the states -/

/-- Agreement of the states at the positions of `R`. -/
def relD (R : Set ℕ) (w v : Fin t → α) : Prop := ∀ j ∈ R, D.X v j = D.X w j

lemma relD_equiv (R : Set ℕ) : Equivalence (D.relD R) where
  refl _ _ _ := rfl
  symm h j hj := (h j hj).symm
  trans h h' j hj := (h' j hj).trans (h j hj)

/-- The paper's `E_I`: the conditional expectation given the states outside the strict interior
`(a, b)` (uniform word law). -/
def condD (a b : ℕ) (h : (Fin t → α) → ℂ) : (Fin t → α) → ℂ :=
  @avg _ _ (D.relD (Set.Ioo a b)ᶜ) (Classical.decRel _) h

/-- On functions of the states, the letter-resampling projection is the paper's `E_I`. -/
theorem E_eq_condD {a b : ℕ} (hab : a ≤ b) {h : (Fin t → α) → ℂ} (hh : D.DepOn Set.univ h) :
    D.E a b h = D.condD a b h := by
  classical
  have hle : ∀ w v, D.rel a b w v → D.relD (Set.Ioo a b)ᶜ w v := fun w v hwv j hj =>
    D.X_of_rel hwv (by simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hj; omega)
  have hloc := D.dep_E hab hh (Set.mem_univ a) (Set.mem_univ b)
  have hinv : @avg _ _ (D.relD (Set.Ioo a b)ᶜ) (Classical.decRel _) (D.E a b h) = D.E a b h :=
    @avg_of_inv _ _ _ (Classical.decRel _) (D.relD_equiv _) _ fun w v hwv =>
      hloc v w fun j hj => hwv j (by simpa using hj.2)
  unfold condD
  rw [← hinv, E_apply]
  exact @avg_tower _ _ _ _ _ (Classical.decRel _) (D.rel_equiv a b) (D.relD_equiv _) hle h

end Driven

end CriticalCounting.Walks.Prop31.Top
