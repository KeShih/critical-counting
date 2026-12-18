import CriticalCounting.Walks.Prop31.Scale.Path

/-!
# Walks/Prop31/Scale/Part: partitions, letter blocks, bridge laws, disintegration (B1 S4 = A10)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4 "The
projections" (`paper/critical-counting-walks.tex`): "For disjoint interiors the Markov property
gives conditional independence given the exterior", and "One scale": conditional on the boundary
darts, the interval interiors are independent.

Blueprint `B1-sec4.md` §1.4, S4 and A10 (left to this lane by L2).

## Objects

* `Part t`: a partition `0 = p 0 < p 1 < ⋯ < p m = t` of `[0, t]` (`p : ℕ → ℕ`; values beyond
  `m` are irrelevant).  Block `a : Fin m` has length `len a = p (a+1) − p a ≥ 1`.
* `split : Word d t → ∀ a, Word d (len a)` (letter blocks) and its inverse `concat`
  (`splitEquiv`, a bijection by injectivity and cardinality).
* `bdry P q σ₀ u j`: the boundary darts (nominal dart at `p j` of `concat u` from `σ₀`);
  `bdry_succ`: `b_{a+1} = dEnd(b_a, u_a)`; `eq_bdry_iff`.
* `trans P ℓ β β' = Q^ℓ(β, β') = d^{-ℓ} #{v : dEnd β v = β'}` (stochastic in `β'`);
  `bLaw P q σ₀ b = π(b) = 1[b₀ = σ₀] Π_a Q(b_a, b_{a+1})`;
  `bridge P q hd b`: the product of the bridge laws `ν_{b,a}(v) = 1[dEnd(b_a, v) = b_{a+1}] d^{-ℓ}/Q`
  (an L2 `PW`; totalized by the uniform law when `Q = 0`, where `π(b) = 0`);
  `unif q hd`: the product of the uniform block laws (`wt = d^{-t}`).
* **S4/A10** `bLaw_mul_wt`: `π(b) ν_b(u) = 1[b = bdry u] d^{-t}`; `disint`:
  `Σ_b π(b) E_{ν_b}[Ψ_b] = E_unif[Ψ_{bdry u}(u)]` for every `b`-indexed family; `unif_E`:
  `E_unif[Φ ∘ concat] = Σ_w d^{-t} Φ(w)`; `sum_bLaw = 1`.
* `condTail P q hd σ₀ φ K = Σ_b π(b) τ^{ν_b}_{>K}(φ ∘ concat)` (B1 `Tail_{>K}(φ; p)`).

## Deviations
* Blocks are indexed from `0` (B1 indexes intervals from `1`); `b : Fin (m+1) → Option Dart` ranges
  over all tuples (`π(b) = 0` off the support), so no support restriction is needed in sums.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top

/-- A partition `0 = p 0 < p 1 < ⋯ < p m = t` of `[0, t]` into consecutive intervals. -/
structure Part (t : ℕ) where
  m : ℕ
  p : ℕ → ℕ
  zero : p 0 = 0
  last : p m = t
  lt : ∀ a, a < m → p a < p (a + 1)

namespace Part

variable {t : ℕ} (q : Part t)

lemma p_le_p {a b : ℕ} (hab : a ≤ b) (hb : b ≤ q.m) : q.p a ≤ q.p b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (q.lt b (by omega)).le

lemma p_lt_p {a b : ℕ} (hab : a < b) (hb : b ≤ q.m) : q.p a < q.p b :=
  lt_of_lt_of_le (q.lt a (by omega)) (q.p_le_p (by omega) hb)

lemma le_p {a : ℕ} (ha : a ≤ q.m) : a ≤ q.p a := by
  induction a with
  | zero => omega
  | succ a ih => have := q.lt a (by omega); have := ih (by omega); omega

lemma m_le : q.m ≤ t := by
  have := q.le_p (le_refl q.m); rwa [q.last] at this

lemma p_le {a : ℕ} (ha : a ≤ q.m) : q.p a ≤ t := by
  have := q.p_le_p ha (le_refl q.m); rwa [q.last] at this

/-- The length of block `a`. -/
def len (a : Fin q.m) : ℕ := q.p ((a : ℕ) + 1) - q.p a

lemma p_add_len (a : Fin q.m) : q.p a + q.len a = q.p ((a : ℕ) + 1) := by
  have := q.lt a a.isLt; unfold len; omega

lemma one_le_len (a : Fin q.m) : 1 ≤ q.len a := by
  have := q.lt a a.isLt; unfold len; omega

lemma pos_lt (a : Fin q.m) {i : ℕ} (hi : i < q.len a) : q.p a + i < t := by
  have h1 := q.p_add_len a
  have h2 := q.p_le (a := (a : ℕ) + 1) (by omega)
  omega

lemma exists_blk {i : ℕ} (hi : i < t) : ∃ a : Fin q.m, q.p a ≤ i ∧ i < q.p ((a : ℕ) + 1) := by
  classical
  set a := Nat.findGreatest (fun a => q.p a ≤ i) q.m with ha
  have h1 : q.p a ≤ i := Nat.findGreatest_spec (P := fun a => q.p a ≤ i) (Nat.zero_le _)
    (by rw [q.zero]; exact Nat.zero_le _)
  have h2 : a ≤ q.m := Nat.findGreatest_le _
  have h3 : a < q.m := by
    rcases Nat.lt_or_ge a q.m with h | h
    · exact h
    · have : a = q.m := by omega
      rw [this, q.last] at h1; omega
  refine ⟨⟨a, h3⟩, h1, ?_⟩
  have := Nat.findGreatest_is_greatest (P := fun a => q.p a ≤ i) (k := a + 1) (Nat.lt_succ_self _)
    (by omega)
  simpa using this

lemma blk_unique {i : ℕ} {a a' : Fin q.m} (h1 : q.p a ≤ i) (h2 : i < q.p ((a : ℕ) + 1))
    (h1' : q.p a' ≤ i) (h2' : i < q.p ((a' : ℕ) + 1)) : a = a' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have := q.p_le_p (a := (a : ℕ) + 1) (b := a') (by omega) a'.isLt.le; omega
  · have := q.p_le_p (a := (a' : ℕ) + 1) (b := a) (by omega) a.isLt.le; omega

/-! ### Letter blocks -/

variable {d : ℕ}

/-- The letter blocks of a word. -/
def split (w : Word d t) : ∀ a : Fin q.m, Word d (q.len a) :=
  fun a i => w ⟨q.p a + i, q.pos_lt a i.isLt⟩

lemma split_injective : Function.Injective (q.split (d := d)) := by
  intro w w' h
  funext k
  obtain ⟨a, h1, h2⟩ := q.exists_blk k.isLt
  have hk : (k : ℕ) - q.p a < q.len a := by have := q.p_add_len a; omega
  have e := congr_fun (congr_fun h a) ⟨(k : ℕ) - q.p a, hk⟩
  simp only [split] at e
  have hk' : (⟨q.p a + ((k : ℕ) - q.p a), q.pos_lt a hk⟩ : Fin t) = k := Fin.ext (by simp; omega)
  rw [hk'] at e
  exact e

lemma sum_len : ∑ a : Fin q.m, q.len a = t := by
  have h : ∀ j, j ≤ q.m → ∑ i ∈ range j, (q.p (i + 1) - q.p i) = q.p j := by
    intro j
    induction j with
    | zero => intro; simp [q.zero]
    | succ j ih =>
      intro hj
      rw [sum_range_succ, ih (by omega)]
      have := q.lt j (by omega)
      omega
  rw [show ∑ a : Fin q.m, q.len a = ∑ a : Fin q.m, (q.p ((a : ℕ) + 1) - q.p a) from rfl,
    Fin.sum_univ_eq_sum_range (fun i => q.p (i + 1) - q.p i), h q.m le_rfl, q.last]

lemma card_blocks : Fintype.card (∀ a : Fin q.m, Word d (q.len a)) = Fintype.card (Word d t) := by
  have h : ∀ a : Fin q.m, Fintype.card (Word d (q.len a)) = d ^ q.len a := fun a => by simp [Word]
  rw [Fintype.card_pi, prod_congr rfl (fun a _ => h a), prod_pow_eq_pow_sum, q.sum_len]
  simp [Word]

/-- Splitting into letter blocks is a bijection. -/
def splitEquiv : Word d t ≃ ∀ a : Fin q.m, Word d (q.len a) :=
  Equiv.ofBijective q.split
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨q.split_injective, q.card_blocks.symm⟩)

/-- Concatenation of letter blocks. -/
def concat (u : ∀ a : Fin q.m, Word d (q.len a)) : Word d t := q.splitEquiv.symm u

lemma split_concat (u : ∀ a : Fin q.m, Word d (q.len a)) : q.split (q.concat u) = u :=
  q.splitEquiv.apply_symm_apply u

lemma concat_split (w : Word d t) : q.concat (q.split w) = w := q.splitEquiv.symm_apply_apply w

lemma concat_apply (u : ∀ a : Fin q.m, Word d (q.len a)) (a : Fin q.m) {i : ℕ}
    (hi : i < q.len a) : q.concat u ⟨q.p a + i, q.pos_lt a hi⟩ = u a ⟨i, hi⟩ := by
  have := congr_fun (congr_fun (q.split_concat u) a) ⟨i, hi⟩
  simpa [split] using this

/-- A letter outside block `a` does not see an update of block `a`. -/
lemma concat_update_apply (u : ∀ a : Fin q.m, Word d (q.len a)) (a : Fin q.m)
    (v : Word d (q.len a)) (k : Fin t) (hk : ¬ (q.p a ≤ k ∧ (k : ℕ) < q.p ((a : ℕ) + 1))) :
    q.concat (Function.update u a v) k = q.concat u k := by
  obtain ⟨a', h1, h2⟩ := q.exists_blk k.isLt
  have hne : a' ≠ a := fun h => hk (h ▸ ⟨h1, h2⟩)
  have hk' : (k : ℕ) - q.p a' < q.len a' := by have := q.p_add_len a'; omega
  have e : k = ⟨q.p a' + ((k : ℕ) - q.p a'), q.pos_lt a' hk'⟩ := Fin.ext (by simp; omega)
  rw [e, concat_apply _ _ _ hk', concat_apply _ _ _ hk', Function.update_of_ne hne]

/-- Inside block `a` the update is read. -/
lemma concat_update_self (u : ∀ a : Fin q.m, Word d (q.len a)) (a : Fin q.m)
    (v : Word d (q.len a)) {i : ℕ} (hi : i < q.len a) :
    q.concat (Function.update u a v) ⟨q.p a + i, q.pos_lt a hi⟩ = v ⟨i, hi⟩ := by
  rw [concat_apply, Function.update_self]

/-! ### Boundary darts -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (P : PortNumbering G d)

/-- Darts of the concatenation inside block `a` are the darts of `u a` from the dart at `p a`. -/
lemma drt_concat (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) (a : Fin q.m)
    {i : ℕ} (hi : i ≤ q.len a) :
    drt P σ₀ (q.concat u) (q.p a + i) = drt P (drt P σ₀ (q.concat u) (q.p a)) (u a) i := by
  have h1 := q.p_add_len a
  have h2 := q.p_le (a := (a : ℕ) + 1) (by omega)
  exact drt_shift P σ₀ (q.concat u) (u a) (by omega) (fun i h => (q.concat_apply u a h).symm) i hi

/-- The boundary darts of a block assignment. -/
def bdry (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) :
    Fin (q.m + 1) → Option (Dart V d) := fun j => drt P σ₀ (q.concat u) (q.p j)

lemma bdry_zero (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) :
    q.bdry P σ₀ u 0 = σ₀ := by
  simp [bdry, q.zero]

lemma bdry_castSucc (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a))
    (a : Fin q.m) : q.bdry P σ₀ u a.castSucc = drt P σ₀ (q.concat u) (q.p a) := rfl

lemma bdry_succ (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) (a : Fin q.m) :
    q.bdry P σ₀ u a.succ = dEnd P (q.bdry P σ₀ u a.castSucc) (u a) := by
  simp only [bdry, Fin.val_succ, Fin.val_castSucc, dEnd]
  rw [← q.p_add_len a, q.drt_concat P σ₀ u a le_rfl]

lemma eq_bdry_iff (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a))
    (b : Fin (q.m + 1) → Option (Dart V d)) :
    b = q.bdry P σ₀ u ↔ b 0 = σ₀ ∧ ∀ a : Fin q.m, dEnd P (b a.castSucc) (u a) = b a.succ := by
  constructor
  · rintro rfl
    exact ⟨q.bdry_zero P σ₀ u, fun a => (q.bdry_succ P σ₀ u a).symm⟩
  · rintro ⟨h0, hs⟩
    funext j
    induction j using Fin.induction with
    | zero => rw [h0, q.bdry_zero]
    | succ a ih => rw [← hs a, ih, q.bdry_succ]

/-- The boundary dart at the start of block `a` does not depend on block `a` (nor later ones). -/
lemma bdry_update_castSucc (σ₀ : Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a))
    (a : Fin q.m) (v : Word d (q.len a)) :
    q.bdry P σ₀ (Function.update u a v) a.castSucc = q.bdry P σ₀ u a.castSucc := by
  simp only [bdry, Fin.val_castSucc]
  refine drt_congr P σ₀ _ (q.p_le a.isLt.le) (q.p_le a.isLt.le) fun i h h' hi => ?_
  exact q.concat_update_apply u a v ⟨i, h⟩ (by simp; omega)

/-! ### Transitions, boundary laws and bridge laws -/

/-- The interval transition probability `Q^ℓ(β, β') = d^{-ℓ} #{v : dEnd β v = β'}`. -/
def trans (ℓ : ℕ) (β β' : Option (Dart V d)) : ℝ :=
  ((d : ℝ)⁻¹) ^ ℓ * ((univ.filter fun v : Word d ℓ => dEnd P β v = β').card : ℝ)

lemma trans_nonneg (ℓ : ℕ) (β β' : Option (Dart V d)) : 0 ≤ trans P ℓ β β' := by
  unfold trans; positivity

lemma trans_eq_sum (ℓ : ℕ) (β β' : Option (Dart V d)) :
    trans P ℓ β β' = ∑ v : Word d ℓ, if dEnd P β v = β' then ((d : ℝ)⁻¹) ^ ℓ else 0 := by
  rw [trans, card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- Push-forward of the uniform block law to its endpoint. -/
lemma sum_mul_trans (ℓ : ℕ) (β : Option (Dart V d)) (F : Option (Dart V d) → ℝ) :
    ∑ β', trans P ℓ β β' * F β' = ∑ v : Word d ℓ, ((d : ℝ)⁻¹) ^ ℓ * F (dEnd P β v) := by
  simp_rw [trans_eq_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single (dEnd P β v)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma card_word (ℓ : ℕ) : (Fintype.card (Word d ℓ) : ℝ) = (d : ℝ) ^ ℓ := by
  simp [Fintype.card_fin]

lemma sum_unif (hd : 0 < d) (ℓ : ℕ) : ∑ _v : Word d ℓ, ((d : ℝ)⁻¹) ^ ℓ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, card_word, ← mul_pow, mul_inv_cancel₀ (by positivity),
    one_pow]

lemma sum_trans (hd : 0 < d) (ℓ : ℕ) (β : Option (Dart V d)) : ∑ β', trans P ℓ β β' = 1 := by
  have := sum_mul_trans P ℓ β (fun _ => 1)
  simp only [mul_one] at this
  rw [this, sum_unif hd]

lemma trans_pos (hd : 0 < d) {ℓ : ℕ} {β β' : Option (Dart V d)} (v : Word d ℓ)
    (h : dEnd P β v = β') : 0 < trans P ℓ β β' := by
  unfold trans
  have : 0 < (univ.filter fun v : Word d ℓ => dEnd P β v = β').card :=
    card_pos.2 ⟨v, by simp [h]⟩
  positivity

/-- The boundary law `π(b) = 1[b₀ = σ₀] Π_a Q(b_a, b_{a+1})`. -/
def bLaw (σ₀ : Option (Dart V d)) (b : Fin (q.m + 1) → Option (Dart V d)) : ℝ :=
  (if b 0 = σ₀ then 1 else 0) * ∏ a : Fin q.m, trans P (q.len a) (b a.castSucc) (b a.succ)

lemma bLaw_nonneg (σ₀ : Option (Dart V d)) (b : Fin (q.m + 1) → Option (Dart V d)) :
    0 ≤ q.bLaw P σ₀ b := by
  unfold bLaw
  exact mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun a _ => trans_nonneg P _ _ _)

/-- The weight of the bridge law of block `a` (uniform if the transition is impossible). -/
def brW (b : Fin (q.m + 1) → Option (Dart V d)) (a : Fin q.m) (v : Word d (q.len a)) : ℝ :=
  if 0 < trans P (q.len a) (b a.castSucc) (b a.succ) then
    (if dEnd P (b a.castSucc) v = b a.succ then
      ((d : ℝ)⁻¹) ^ q.len a / trans P (q.len a) (b a.castSucc) (b a.succ) else 0)
  else ((d : ℝ)⁻¹) ^ q.len a

/-- The product of the bridge laws given the boundary darts `b`. -/
def bridge (hd : 0 < d) (b : Fin (q.m + 1) → Option (Dart V d)) :
    Anova.PW (fun a : Fin q.m => Word d (q.len a)) where
  p := q.brW P b
  nonneg a v := by
    unfold brW
    split_ifs with h1 h2
    · exact div_nonneg (by positivity) h1.le
    · exact le_rfl
    · positivity
  sum_one a := by
    unfold brW
    split_ifs with h1
    · have : ∑ v : Word d (q.len a), (if dEnd P (b a.castSucc) v = b a.succ then
          ((d : ℝ)⁻¹) ^ q.len a / trans P (q.len a) (b a.castSucc) (b a.succ) else 0) =
          (∑ v : Word d (q.len a), if dEnd P (b a.castSucc) v = b a.succ then
            ((d : ℝ)⁻¹) ^ q.len a else 0) / trans P (q.len a) (b a.castSucc) (b a.succ) := by
        rw [sum_div]; exact sum_congr rfl fun v _ => by split_ifs <;> simp
      rw [this, ← trans_eq_sum, div_self h1.ne']
    · exact sum_unif hd _

/-- The product of the uniform block laws. -/
def unif (hd : 0 < d) : Anova.PW (fun a : Fin q.m => Word d (q.len a)) where
  p a _ := ((d : ℝ)⁻¹) ^ q.len a
  nonneg a _ := by positivity
  sum_one a := sum_unif hd _

lemma unif_wt (hd : 0 < d) (u : ∀ a : Fin q.m, Word d (q.len a)) :
    (q.unif hd).wt u = ((d : ℝ)⁻¹) ^ t := by
  unfold Anova.PW.wt
  simp only [unif]
  rw [prod_pow_eq_pow_sum, q.sum_len]

/-- **S4**: `π(b) ν_b(u) = 1[b = bdry u] · d^{-t}`. -/
theorem bLaw_mul_wt (hd : 0 < d) (σ₀ : Option (Dart V d)) (b : Fin (q.m + 1) → Option (Dart V d))
    (u : ∀ a : Fin q.m, Word d (q.len a)) :
    q.bLaw P σ₀ b * (q.bridge P hd b).wt u =
      (if b = q.bdry P σ₀ u then 1 else 0) * (q.unif hd).wt u := by
  by_cases hb : b = q.bdry P σ₀ u
  · rw [if_pos hb, one_mul]
    obtain ⟨h0, hs⟩ := (q.eq_bdry_iff P σ₀ u b).1 hb
    have hT : ∀ a : Fin q.m, 0 < trans P (q.len a) (b a.castSucc) (b a.succ) :=
      fun a => trans_pos P hd (u a) (hs a)
    unfold bLaw Anova.PW.wt
    rw [if_pos h0, one_mul, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    simp only [bridge, brW, unif, if_pos (hT a), if_pos (hs a)]
    field_simp
    exact div_self (hT a).ne'
  · rw [if_neg hb, zero_mul]
    rw [q.eq_bdry_iff] at hb
    by_cases h0 : b 0 = σ₀
    · have : ∃ a : Fin q.m, dEnd P (b a.castSucc) (u a) ≠ b a.succ := by
        by_contra hc; push Not at hc; exact hb ⟨h0, hc⟩
      obtain ⟨a, ha⟩ := this
      by_cases hT : 0 < trans P (q.len a) (b a.castSucc) (b a.succ)
      · have : (q.bridge P hd b).wt u = 0 :=
          prod_eq_zero (mem_univ a) (by simp [bridge, brW, hT, ha])
        rw [this, mul_zero]
      · have hz : trans P (q.len a) (b a.castSucc) (b a.succ) = 0 :=
          le_antisymm (not_lt.1 hT) (trans_nonneg P _ _ _)
        have : q.bLaw P σ₀ b = 0 := by
          unfold bLaw; rw [prod_eq_zero (mem_univ a) hz, mul_zero]
        rw [this, zero_mul]
    · simp [bLaw, h0]

/-- **S4 / A10 (disintegration)**: for every family `Ψ_b` of functions of the blocks,
`Σ_b π(b) E_{ν_b}[Ψ_b] = E_unif[Ψ_{bdry u}(u)]`. -/
theorem disint (hd : 0 < d) (σ₀ : Option (Dart V d)) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Ψ : (Fin (q.m + 1) → Option (Dart V d)) → (∀ a : Fin q.m, Word d (q.len a)) → M) :
    ∑ b, q.bLaw P σ₀ b • (q.bridge P hd b).E (Ψ b) =
      (q.unif hd).E (fun u => Ψ (q.bdry P σ₀ u) u) := by
  simp only [Anova.PW.E, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [q.bLaw_mul_wt P hd σ₀]
  rw [sum_eq_single (q.bdry P σ₀ u)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma unif_E (hd : 0 < d) {M : Type*} [AddCommGroup M] [Module ℝ M] (Φ : Word d t → M) :
    (q.unif hd).E (fun u => Φ (q.concat u)) = ∑ w, ((d : ℝ)⁻¹) ^ t • Φ w := by
  unfold Anova.PW.E
  simp_rw [q.unif_wt hd]
  exact q.splitEquiv.symm.sum_comp (fun w => ((d : ℝ)⁻¹) ^ t • Φ w)

lemma sum_bLaw (hd : 0 < d) (σ₀ : Option (Dart V d)) : ∑ b, q.bLaw P σ₀ b = 1 := by
  have := q.disint P hd σ₀ (M := ℝ) (fun _ _ => 1)
  simp only [Anova.PW.E_const, smul_eq_mul, mul_one] at this
  exact this

/-- On the support of `π(b) ν_b`, the boundary darts are those of the assignment. -/
lemma bdry_eq_of_pos (hd : 0 < d) {σ₀ : Option (Dart V d)} {b : Fin (q.m + 1) → Option (Dart V d)}
    (hb : 0 < q.bLaw P σ₀ b) {u : ∀ a : Fin q.m, Word d (q.len a)}
    (hu : (q.bridge P hd b).wt u ≠ 0) : b = q.bdry P σ₀ u := by
  by_contra h
  have := q.bLaw_mul_wt P hd σ₀ b u
  rw [if_neg h, zero_mul] at this
  exact mul_ne_zero hb.ne' hu this

/-- The conditional tail `Tail_{>K}(φ; p) = Σ_b π(b) τ^{ν_b}_{>K}(φ ∘ concat)` (B1 §1.5). -/
def condTail (hd : 0 < d) (σ₀ : Option (Dart V d)) (φ : Word d t → ℂ) (K : ℕ) : ℝ :=
  ∑ b, q.bLaw P σ₀ b * (q.bridge P hd b).tail K (fun u => φ (q.concat u))

end Part

end CriticalCounting.Walks.Prop31.Scale
