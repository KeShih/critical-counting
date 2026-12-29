import CritFPTAS.AlgTSDP

/-!
# LINORACLE-KEYS: effective layered keys of a public table

Design: `formalization/reports/LO-design.md` (part A).  Inventory node LINORACLE-KEYS.

The key type `TKey V d = ℕ × Option V × V × Letter d × List (TrialReport V d)` (`AlgTRep`) is
infinite, but a reading of a public table `𝔗` on histories of length `≤ t` queries only finitely
many keys: a time `j < t`, an incoming dart `(pred, cur)` of a live run, a raw letter, and the list
of an **effective joint outcome** (`DirectedProblem.effOutcomes`, `PublicTableBall`).  This file
defines that finite set and proves the three facts the procedure specifications need.

* `darts P` — the darts that can occur: `cur ∈ S` and `pred = none` or a `G[S]`-neighbour of `cur`
  (`run_mem_darts`, from the run invariants).  `card_darts_le`: at most `|S|·(d+2)`.
* `effKeys P 𝔗 t : Finset (TKey V d)` — **(A2) the explicit enumeration**: the image of
  `range t × darts P × Letter d × effOutcomes`.  `mem_effKeys` characterizes it.
* **(A1)** `card_effKeys_le`: `|effKeys P 𝔗 t| ≤ t·|darts|·|Letter d|·N^k q^{k m}` for supports of at
  most `N` tuples of length at most `m` (`card_effOutcomes_le`); `card_effKeys_le_tabW`: with a table
  bound `TabBound 𝔗 K Ns mm B`, `≤ t·(|S|(d+2))·|Letter d|·(tabW + 1)` — polynomial in
  `(n, t, tabW)` for fixed `d`.
* **(A3) restriction congruence.**
  - `tableAgg_congr`, `readFn_congr`, `slice_readFn_congr`: key-space data that agree on
    `effKeys P 𝔗 t` have the same reading on every history of length `≤ t` (hence the same level-`t`
    slice, the object `ContactIntSpecT` integrates against).
  - `valT_congr_lt`, `valT_congr_effKeys`: a layered objective after `t` layers sees only its entries
    of time `< t`; if those keys are effective, it sees only `effKeys`.
  - `zeroOff`: switching off every key outside a finite set keeps unit data unit
    (`unitData_zeroOff`), and keeps readings (`readFn_zeroOff`) and objective values
    (`valT_zeroOff`) — so "uniformly over all unit key-space data" may be checked on data supported
    on `effKeys`.
  - `restrictL` (`CritFPTAS.LOT.restrictL`; one entry per listed key): `mat_restrictL`,
    `admissible_restrictL`, `len_restrictL_le`, `eval_restrictL` — a compressed product may drop
    every entry off the effective keys without changing its evaluation at levels `≤ t`; then it has
    at most `|effKeys|` entries.  `mixRestrictL` and `levelNormSq_mixRestrictL` lift this to
    mixtures and to the level norm of `CompressSpecT`.
  - `forall_unitData_iff_effKeys` (one objective) and `forall_unitData_iff_effKeys₂` (the pair of
    objectives under one quantifier, as in `ContactIntSpecT`).

Consumers (LO-design.md §A.2): `ContactIntSpecT` (its accuracy clause quantifies over all unit
key-space data, and only effective keys are seen by the (A5) slice; its output size needs the entry
count `≤ |effKeys|`), `CompressSpecT` (entries `≤ |effKeys|` via `eval_restrictL`; this bounds only
the entry count — the width, the bit lengths of the entries and the mixture length of a restricted
output are not bounded here, so (A3) is a necessary, not a sufficient, ingredient of the
input-independent size clause of `CompressSpecT`), and through them the learner's representation
sizes (`run_size_polyT`).  `LinOracleSpecT` itself does not need part A: its size bound is in terms
of `size o`, which already counts the entries of `o`.

No new hypotheses; every statement here is proved.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace LOT

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## A.0 Darts -/

section Darts

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The darts that can occur** in `P`: current vertex in `S`, arrival tail `none` or a
`G[S]`-neighbour of the current vertex. -/
def darts (P : DirectedProblem V d) : Finset (Option V × V) :=
  P.S.biUnion fun c => (insert none ((P.GS.neighborFinset c).image some)).image fun p => (p, c)

theorem mem_darts {P : DirectedProblem V d} {p : Option V} {c : V} :
    (p, c) ∈ darts P ↔ c ∈ P.S ∧ (p = none ∨ ∃ x, p = some x ∧ P.GS.Adj c x) := by
  simp only [darts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc', p', hp', rfl, rfl⟩
    refine ⟨hc', ?_⟩
    rcases hp' with rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, rfl, hx⟩
  · rintro ⟨hc, hp⟩
    refine ⟨c, hc, p, ?_, rfl, rfl⟩
    rcases hp with rfl | ⟨x, rfl, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, rfl⟩

/-- At most `|S|·(d+2)` darts. -/
theorem card_darts_le (P : DirectedProblem V d) : (darts P).card ≤ P.S.card * (d + 2) := by
  unfold darts
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ c ∈ P.S, ((insert none ((P.GS.neighborFinset c).image some)).image
        fun p => (p, c)).card
      ≤ ∑ _c ∈ P.S, (d + 2) := Finset.sum_le_sum fun c _ => by
        refine Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans ?_)
        have h1 := Finset.card_image_le (s := P.GS.neighborFinset c) (f := some)
        have h2 : (P.GS.neighborFinset c).card ≤ d + 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le c
        omega
    _ = P.S.card * (d + 2) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Live runs use darts**: the state reached by a live history has its incoming dart in
`darts P`. -/
theorem run_mem_darts (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {st : WalkState V}
    (h : P.run w = some st) : (st.pred, st.cur) ∈ darts P := by
  have I := P.run_inv w st h
  refine mem_darts.2 ⟨I.sub I.cur_mem, ?_⟩
  rcases hp : st.pred with _ | x
  · exact Or.inl rfl
  · exact Or.inr ⟨x, rfl, P.run_pred_GS_adj w st h x hp⟩

end Darts

/-! ## A.1–A.2 The effective keys: enumeration and cardinality -/

section EffKeys

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **(A2) The effective keys at level `t`**: time `j < t`, a dart of `P`, a raw letter, and the
list of an effective joint outcome at `(j, pred, cur, ℓ)`.  An explicit finite enumeration (a
`Finset` built from `range`, `darts`, `univ` and `effOutcomes`). -/
def effKeys (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t : ℕ) : Finset (TKey V d) :=
  ((Finset.range t) ×ˢ (darts P ×ˢ (Finset.univ : Finset (Letter d)))).biUnion fun x =>
    (P.effOutcomes 𝔗 x.1 x.2.1.1 x.2.1.2 x.2.2).image fun o =>
      ((x.1, x.2.1.1, x.2.1.2, x.2.2, List.ofFn o) : TKey V d)

theorem mem_effKeys {P : DirectedProblem V d} {𝔗 : PublicTable V d} {t : ℕ} {κ : TKey V d} :
    κ ∈ effKeys P 𝔗 t ↔ κ.1 < t ∧ (κ.2.1, κ.2.2.1) ∈ darts P ∧
      ∃ o ∈ P.effOutcomes 𝔗 κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1, List.ofFn o = κ.2.2.2.2 := by
  simp only [effKeys, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨hj, hd⟩, o, ho, rfl⟩
    exact ⟨hj, hd, o, ho, rfl⟩
  · rintro ⟨hj, hd, o, ho, hL⟩
    refine ⟨(κ.1, (κ.2.1, κ.2.2.1), κ.2.2.2.1), ⟨hj, hd⟩, o, ho, ?_⟩
    obtain ⟨j, p, c, ℓ, L⟩ := κ
    simp only at hL ⊢
    rw [hL]

/-- Effective keys are monotone in the level. -/
theorem effKeys_mono {P : DirectedProblem V d} {𝔗 : PublicTable V d} {t t' : ℕ} (h : t ≤ t') :
    effKeys P 𝔗 t ⊆ effKeys P 𝔗 t' := fun κ hκ => by
  rw [mem_effKeys] at hκ ⊢
  exact ⟨lt_of_lt_of_le hκ.1 h, hκ.2⟩

/-- **The key queried by a live step is effective**: at a live history `w` of length `j < t` with
state `st`, raw letter `ℓ` and a joint tuple `T` of the support, the key
`(j, pred, cur, ℓ, report)` lies in `effKeys P 𝔗 t`. -/
theorem key_mem_effKeys (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t j : ℕ} (hj : j < t)
    (w : Word d j) {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d)
    {T : Fin 𝔗.k → List V} (hT : T ∈ Fintype.piFinset fun i => 𝔗.supp i j st.pred st.cur ℓ) :
    ((j, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) : TKey V d) ∈ effKeys P 𝔗 t :=
  mem_effKeys.2 ⟨hj, run_mem_darts P w hst, _, P.report_mem_effOutcomes_run 𝔗 w hst ℓ hT, rfl⟩

/-- **(A1) Cardinality of the effective keys**, with supports of at most `N` tuples of length at
most `m`: `|effKeys| ≤ t·|darts|·|Letter d|·N^k q^{k m}`. -/
theorem card_effKeys_le (P : DirectedProblem V d) (𝔗 : PublicTable V d) {N m : ℕ}
    (hN : 𝔗.SuppCardLE N) (hm : 𝔗.TupleLenLE m) (t : ℕ) :
    (effKeys P 𝔗 t).card ≤
      t * ((darts P).card * (Fintype.card (Letter d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)))) := by
  unfold effKeys
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ x ∈ (Finset.range t) ×ˢ (darts P ×ˢ (Finset.univ : Finset (Letter d))),
        ((P.effOutcomes 𝔗 x.1 x.2.1.1 x.2.1.2 x.2.2).image fun o =>
          ((x.1, x.2.1.1, x.2.1.2, x.2.2, List.ofFn o) : TKey V d)).card
      ≤ ∑ _x ∈ (Finset.range t) ×ˢ (darts P ×ˢ (Finset.univ : Finset (Letter d))),
          N ^ 𝔗.k * qEff d ^ (𝔗.k * m) :=
        Finset.sum_le_sum fun x _ =>
          Finset.card_image_le.trans (P.card_effOutcomes_le 𝔗 hN hm _ _ _ _)
    _ = t * ((darts P).card * (Fintype.card (Letter d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)))) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_product,
          Finset.card_range, Finset.card_univ]
        ring

/-- The per-context effective-outcome count is at most `tabW + 1` for every table bound. -/
theorem pow_le_tabW_succ {𝔗 : PublicTable V d} {K Ns mm B : ℕ} (hk : 𝔗.k ≤ K) :
    Ns ^ 𝔗.k * qEff d ^ (𝔗.k * mm) ≤ tabW d K Ns mm B + 1 := by
  have hq : 1 ≤ qEff d := by unfold qEff; omega
  unfold tabW
  rcases Nat.eq_zero_or_pos Ns with h0 | hpos
  · subst h0
    rcases Nat.eq_zero_or_pos 𝔗.k with hk0 | hkpos
    · rw [hk0]; simp
    · rw [zero_pow hkpos.ne']; simp
  · have h1 : Ns ^ 𝔗.k ≤ Ns ^ K := Nat.pow_le_pow_right hpos hk
    have h2 : qEff d ^ (𝔗.k * mm) ≤ qEff d ^ (K * mm) :=
      Nat.pow_le_pow_right hq (Nat.mul_le_mul_right _ hk)
    calc Ns ^ 𝔗.k * qEff d ^ (𝔗.k * mm) ≤ Ns ^ K * qEff d ^ (K * mm) := Nat.mul_le_mul h1 h2
      _ ≤ Ns ^ K * qEff d ^ (K * mm) + B + 1 := by omega

/-- **(A1) in the units of the specifications**: for every table bound,
`|effKeys P 𝔗 t| ≤ t·(|S|(d+2))·|Letter d|·(tabW + 1)`. -/
theorem card_effKeys_le_tabW (P : DirectedProblem V d) (𝔗 : PublicTable V d) {K Ns mm B : ℕ}
    (hB : TabBound 𝔗 K Ns mm B) (t : ℕ) :
    (effKeys P 𝔗 t).card ≤
      t * ((P.S.card * (d + 2)) * (Fintype.card (Letter d) * (tabW d K Ns mm B + 1))) := by
  refine (card_effKeys_le P 𝔗 hB.2.1 hB.2.2.1 t).trans ?_
  gcongr
  · exact card_darts_le P
  · exact pow_le_tabW_succ hB.1

end EffKeys

/-! ## A.3 Restriction congruence -/

section Congr

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **(A3) for one step**: at a history of length `j < t`, data agreeing on `effKeys P 𝔗 t` give
the same draw-averaged step operator. -/
theorem tableStep_congr (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t : ℕ}
    {M M' : TKey V d → E →L[ℝ] E} (h : ∀ κ ∈ effKeys P 𝔗 t, M κ = M' κ) {j : ℕ} (hj : j < t)
    (w : Word d j) (ℓ : Letter d) :
    tableStep P 𝔗 (toTM M 𝔗.k) w ℓ = tableStep P 𝔗 (toTM M' 𝔗.k) w ℓ := by
  unfold tableStep
  split
  · rename_i st hr
    refine Finset.sum_congr rfl fun T hT => ?_
    have hk := key_mem_effKeys P 𝔗 hj w hr ℓ hT
    show (∏ i, (𝔗.law i j st.pred st.cur ℓ (T i) : ℝ)) •
        M (j, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) =
      (∏ i, (𝔗.law i j st.pred st.cur ℓ (T i) : ℝ)) •
        M' (j, st.pred, st.cur, ℓ, List.ofFn (P.report w T))
    rw [h _ hk]
  · rfl

/-- **(A3) for aggregates**: key-space data agreeing on `effKeys P 𝔗 t` have the same aggregate
vector on every history of length `t' ≤ t`. -/
theorem tableAgg_congr (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t : ℕ} (u : E)
    {M M' : TKey V d → E →L[ℝ] E} (h : ∀ κ ∈ effKeys P 𝔗 t, M κ = M' κ) :
    ∀ (t' : ℕ), t' ≤ t → ∀ w : Word d t',
      tableAgg P 𝔗 u (toTM M 𝔗.k) t' w = tableAgg P 𝔗 u (toTM M' 𝔗.k) t' w
  | 0, _, _ => rfl
  | t' + 1, ht, w => by
    simp only [tableAgg]
    rw [tableAgg_congr P 𝔗 u h t' (by omega) (Fin.tail w),
      tableStep_congr P 𝔗 h (by omega) (Fin.tail w) (w 0)]

/-- **(A3) for readings**: data agreeing on `effKeys P 𝔗 t` give the same reading on every
history of length `≤ t`. -/
theorem readFn_congr (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t : ℕ} (u v : E)
    {M M' : TKey V d → E →L[ℝ] E} (h : ∀ κ ∈ effKeys P 𝔗 t, M κ = M' κ) {t' : ℕ} (ht : t' ≤ t)
    (w : Word d t') : readFn P 𝔗 u v M t' w = readFn P 𝔗 u v M' t' w := by
  unfold readFn
  rw [tableAgg_congr P 𝔗 u h t' ht w]

/-- **(A3) for the level-`t` slice** (the argument of the (A5) components in `ContactIntSpecT`). -/
theorem slice_readFn_congr (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t : ℕ) (u v : E)
    {M M' : TKey V d → E →L[ℝ] E} (h : ∀ κ ∈ effKeys P 𝔗 t, M κ = M' κ) :
    slice t (readFn P 𝔗 u v M) = slice t (readFn P 𝔗 u v M') :=
  slice_congr fun w => readFn_congr P 𝔗 u v h le_rfl w

end Congr

section ValCongr

variable {V : Type*} [DecidableEq V] {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **An objective after `t` layers sees only its entries of time `< t`.** -/
theorem valT_congr_lt (o : ObjRepT V d) (t : ℕ) {M M' : TKey V d → E →L[ℝ] E} (u v : E)
    (h : ∀ i : Fin o.ent.length, (o.ent.get i).1.1 < t →
      M (o.ent.get i).1 = M' (o.ent.get i).1) :
    o.valT t M u v = o.valT t M' u v := by
  unfold ObjRepT.valT
  refine mpObjective_congr _ _ _ _ _ _ _ _ fun j hj i => ?_
  by_cases hc : (o.ent.get i).1.1 = j
  · right
    exact h i (hc ▸ hj)
  · left
    simp only [ObjRepT.cores]
    rw [if_neg hc]

/-- An objective sees only the keys of its entries. -/
theorem valT_congr_keys (o : ObjRepT V d) (t : ℕ) {M M' : TKey V d → E →L[ℝ] E} (u v : E)
    (h : ∀ i : Fin o.ent.length, M (o.ent.get i).1 = M' (o.ent.get i).1) :
    o.valT t M u v = o.valT t M' u v :=
  valT_congr_lt o t u v fun i _ => h i

end ValCongr

section ValEff

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **(A3) for objectives**: if every entry key of `o` of time `< t` is effective, data agreeing on
`effKeys P 𝔗 t` give the same value. -/
theorem valT_congr_effKeys (P : DirectedProblem V d) (𝔗 : PublicTable V d) (o : ObjRepT V d)
    (t : ℕ) (hkeys : ∀ i : Fin o.ent.length, (o.ent.get i).1.1 < t →
      (o.ent.get i).1 ∈ effKeys P 𝔗 t)
    {M M' : TKey V d → E →L[ℝ] E} (u v : E) (h : ∀ κ ∈ effKeys P 𝔗 t, M κ = M' κ) :
    o.valT t M u v = o.valT t M' u v :=
  valT_congr_lt o t u v fun i hi => h _ (hkeys i hi)

end ValEff

/-! ## A.3, zero extension: uniformity over all data reduces to effective keys -/

section ZeroOff

variable {V : Type*} [DecidableEq V] {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Switch off every key outside the finite set `K`. -/
noncomputable def zeroOff (K : Finset (TKey V d)) (M : TKey V d → E →L[ℝ] E) :
    TKey V d → E →L[ℝ] E :=
  fun κ => if κ ∈ K then M κ else 0

theorem zeroOff_of_mem {K : Finset (TKey V d)} (M : TKey V d → E →L[ℝ] E) {κ : TKey V d}
    (h : κ ∈ K) : zeroOff K M κ = M κ := if_pos h

theorem unitData_zeroOff (K : Finset (TKey V d)) {u v : E} {M : TKey V d → E →L[ℝ] E}
    (h : UnitData u v M) : UnitData u v (zeroOff K M) := by
  refine ⟨h.1, h.2.1, fun κ => ?_⟩
  unfold zeroOff
  split
  · exact h.2.2 κ
  · rw [norm_zero]; exact zero_le_one

/-- Switching off keys outside a set containing the entry keys does not change the value. -/
theorem valT_zeroOff (o : ObjRepT V d) (t : ℕ) {K : Finset (TKey V d)}
    (hK : ∀ i : Fin o.ent.length, (o.ent.get i).1.1 < t → (o.ent.get i).1 ∈ K)
    (M : TKey V d → E →L[ℝ] E) (u v : E) : o.valT t (zeroOff K M) u v = o.valT t M u v :=
  valT_congr_lt o t u v fun i hi => zeroOff_of_mem M (hK i hi)

end ZeroOff

section ZeroOffRead

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Switching off keys outside a superset of `effKeys P 𝔗 t` does not change the reading at levels
`≤ t`. -/
theorem readFn_zeroOff (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t : ℕ}
    {K : Finset (TKey V d)} (hK : effKeys P 𝔗 t ⊆ K) (u v : E) (M : TKey V d → E →L[ℝ] E)
    {t' : ℕ} (ht : t' ≤ t) (w : Word d t') :
    readFn P 𝔗 u v (zeroOff K M) t' w = readFn P 𝔗 u v M t' w :=
  readFn_congr P 𝔗 u v (fun _ hκ => zeroOff_of_mem M (hK hκ)) ht w

/-- **(A3), the form `ContactIntSpecT` needs**: for an objective whose entry keys of time `< t` are
effective, any property of the pair (objective value, level-`t` slice of the reading) holds for all
real unit key-space data iff it holds for unit data vanishing off `effKeys P 𝔗 t`. -/
theorem forall_unitData_iff_effKeys (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (o : ObjRepT V d) (t : ℕ)
    (hkeys : ∀ i : Fin o.ent.length, (o.ent.get i).1.1 < t → (o.ent.get i).1 ∈ effKeys P 𝔗 t)
    (Φ : ℝ → Fn d → Prop) :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
        (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        Φ (o.valT t M u v) (slice t (readFn P 𝔗 u v M))) ↔
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
        (M : TKey V d → E →L[ℝ] E), UnitData u v M → (∀ κ, κ ∉ effKeys P 𝔗 t → M κ = 0) →
        Φ (o.valT t M u v) (slice t (readFn P 𝔗 u v M))) := by
  constructor
  · intro h E _ _ u v M hU _
    exact h E u v M hU
  · intro h E _ _ u v M hU
    have h1 := h E u v (zeroOff (effKeys P 𝔗 t) M) (unitData_zeroOff _ hU)
      (fun κ hκ => by simp [zeroOff, hκ])
    rwa [valT_zeroOff o t hkeys M u v,
      slice_congr (g := readFn P 𝔗 u v M) fun w => readFn_zeroOff P 𝔗 subset_rfl u v M le_rfl w]
      at h1

/-- **(A3), two-objective form** (the shape of `ContactIntSpecT`, whose accuracy clause puts both
output objectives under one quantifier over unit data): if the entry keys of time `< t` of both
objectives are effective, any property of (value of `o₁`, value of `o₂`, level-`t` slice) holds for
all real unit key-space data iff it holds for unit data vanishing off `effKeys P 𝔗 t`. -/
theorem forall_unitData_iff_effKeys₂ (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (o₁ o₂ : ObjRepT V d) (t : ℕ)
    (hkeys₁ : ∀ i : Fin o₁.ent.length, (o₁.ent.get i).1.1 < t →
      (o₁.ent.get i).1 ∈ effKeys P 𝔗 t)
    (hkeys₂ : ∀ i : Fin o₂.ent.length, (o₂.ent.get i).1.1 < t →
      (o₂.ent.get i).1 ∈ effKeys P 𝔗 t)
    (Φ : ℝ → ℝ → Fn d → Prop) :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
        (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        Φ (o₁.valT t M u v) (o₂.valT t M u v) (slice t (readFn P 𝔗 u v M))) ↔
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
        (M : TKey V d → E →L[ℝ] E), UnitData u v M → (∀ κ, κ ∉ effKeys P 𝔗 t → M κ = 0) →
        Φ (o₁.valT t M u v) (o₂.valT t M u v) (slice t (readFn P 𝔗 u v M))) := by
  constructor
  · intro h E _ _ u v M hU _
    exact h E u v M hU
  · intro h E _ _ u v M hU
    have h1 := h E u v (zeroOff (effKeys P 𝔗 t) M) (unitData_zeroOff _ hU)
      (fun κ hκ => by simp [zeroOff, hκ])
    rwa [valT_zeroOff o₁ t hkeys₁ M u v, valT_zeroOff o₂ t hkeys₂ M u v,
      slice_congr (g := readFn P 𝔗 u v M) fun w => readFn_zeroOff P 𝔗 subset_rfl u v M le_rfl w]
      at h1

end ZeroOffRead

/-! ## A.3 for compressed products: one entry per listed key -/

section Restrict

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Restriction of a product to a list of keys**: for each listed key, its first entry (if any).
The matrix of a listed key is unchanged (`mat_restrictL`), every other key reads `0`. -/
def restrictL (c : CPRepT V d) (K : List (TKey V d)) : CPRepT V d :=
  ⟨c.r, K.filterMap fun κ => c.ent.find? fun e => decide (e.key = κ), c.u, c.v⟩

theorem key_of_mem_restrictL {c : CPRepT V d} {K : List (TKey V d)} {e : CEntry V d c.r}
    (he : e ∈ (restrictL c K).ent) : e ∈ c.ent ∧ e.key ∈ K := by
  change e ∈ K.filterMap (fun κ => c.ent.find? fun e => decide (e.key = κ)) at he
  rw [List.mem_filterMap] at he
  obtain ⟨κ, hκ, hf⟩ := he
  have h1 := List.mem_of_find?_eq_some hf
  have h2 := List.find?_some hf
  simp only [decide_eq_true_eq] at h2
  exact ⟨h1, h2 ▸ hκ⟩

theorem len_restrictL_le (c : CPRepT V d) (K : List (TKey V d)) :
    (restrictL c K).ent.length ≤ K.length :=
  List.length_filterMap_le _ _

theorem admissible_restrictL {c : CPRepT V d} (hc : c.Admissible) (K : List (TKey V d)) :
    (restrictL c K).Admissible :=
  ⟨hc.1, hc.2.1, fun e he => hc.2.2 e (key_of_mem_restrictL he).1⟩

/-- `mat` through `Option.getD`. -/
theorem mat_eq_getD (c : CPRepT V d) (κ : TKey V d) :
    c.mat κ = ((c.ent.find? fun e => decide (e.key = κ)).map CEntry.A).getD 0 := by
  unfold CPRepT.mat
  cases List.find? (fun e => decide (e.key = κ)) c.ent <;> rfl

/-- Auxiliary: `find?` on a `filterMap` of first entries. -/
theorem find?_restrictL (c : CPRepT V d) (κ : TKey V d) :
    ∀ K : List (TKey V d),
      (K.filterMap fun κ' => c.ent.find? fun e => decide (e.key = κ')).find?
          (fun e => decide (e.key = κ)) =
        if κ ∈ K then c.ent.find? (fun e => decide (e.key = κ)) else none
  | [] => by simp
  | κ' :: K => by
    rcases hf : c.ent.find? (fun e => decide (e.key = κ')) with _ | e
    · rw [List.filterMap_cons_none (f := fun κ' => c.ent.find? fun e => decide (e.key = κ'))
        (a := κ') hf, find?_restrictL c κ K]
      by_cases hκ : κ ∈ K
      · rw [if_pos hκ, if_pos (List.mem_cons_of_mem _ hκ)]
      · rw [if_neg hκ]
        by_cases he : κ = κ'
        · subst he; rw [if_pos List.mem_cons_self, hf]
        · rw [if_neg (by simp [he, hκ])]
    · rw [List.filterMap_cons_some (f := fun κ' => c.ent.find? fun e => decide (e.key = κ'))
        (a := κ') hf]
      have hk := List.find?_some hf
      simp only [decide_eq_true_eq] at hk
      rw [List.find?_cons]
      by_cases he : e.key = κ
      · have : κ = κ' := he ▸ hk
        subst this
        rw [if_pos List.mem_cons_self, hf]
        simp [he]
      · simp only [he, decide_false]
        rw [find?_restrictL c κ K]
        have hne : κ ≠ κ' := fun h => he (hk.trans h.symm)
        by_cases hκ : κ ∈ K
        · rw [if_pos hκ, if_pos (List.mem_cons_of_mem _ hκ)]
        · rw [if_neg hκ, if_neg (by simp [hne, hκ])]

/-- A size bound for the restriction: at most one entry per listed key. -/
theorem size_restrictL_le (c : CPRepT V d) (K : List (TKey V d)) {B : ℕ}
    (hB : ∀ e ∈ c.ent, e.size ≤ B) :
    (restrictL c K).size ≤ c.r + K.length * (B + 1) + ∑ i, (sizeQ (c.u i) + sizeQ (c.v i)) := by
  have hlen := len_restrictL_le c K
  have hsum : ((restrictL c K).ent.map CEntry.size).sum ≤ (restrictL c K).ent.length * B := by
    have := List.sum_le_card_nsmul ((restrictL c K).ent.map CEntry.size) B (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hB e (key_of_mem_restrictL he).1)
    simpa using this
  have h2 : (restrictL c K).ent.length * B ≤ K.length * B := Nat.mul_le_mul_right _ hlen
  show c.r + (restrictL c K).ent.length + ((restrictL c K).ent.map CEntry.size).sum +
    ∑ i, (sizeQ (c.u i) + sizeQ (c.v i)) ≤ _
  nlinarith

/-- **The matrix of a listed key is unchanged; unlisted keys read `0`.** -/
theorem mat_restrictL (c : CPRepT V d) (K : List (TKey V d)) (κ : TKey V d) :
    (restrictL c K).mat κ = if κ ∈ K then c.mat κ else 0 := by
  rw [mat_eq_getD, mat_eq_getD]
  show (((K.filterMap fun κ' => c.ent.find? fun e => decide (e.key = κ')).find?
      (fun e => decide (e.key = κ))).map CEntry.A).getD 0 = _
  rw [find?_restrictL c κ K]
  split_ifs <;> rfl

end Restrict

section RestrictEval

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **(A3) for compressed products**: restricting to a list containing every effective key does not
change the evaluation at levels `≤ t`. -/
theorem eval_restrictL (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t : ℕ} (c : CPRepT V d)
    {K : List (TKey V d)} (hK : ∀ κ ∈ effKeys P 𝔗 t, κ ∈ K) {t' : ℕ} (ht : t' ≤ t)
    (w : Word d t') : (restrictL c K).eval P 𝔗 t' w = c.eval P 𝔗 t' w := by
  unfold CPRepT.eval
  refine readFn_congr P 𝔗 _ _ (fun κ hκ => ?_) ht w
  show ratOp ((restrictL c K).mat κ) = ratOp (c.mat κ)
  rw [mat_restrictL, if_pos (hK κ hκ)]
  rfl

/-- The restriction to the enumeration of the effective keys has at most `|effKeys|` entries. -/
theorem len_restrictL_effKeys_le (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t : ℕ)
    (c : CPRepT V d) : (restrictL c (effKeys P 𝔗 t).toList).ent.length ≤ (effKeys P 𝔗 t).card :=
  (len_restrictL_le c _).trans (Finset.length_toList _).le

/-- Restriction of every product of a mixture. -/
def mixRestrictL (m : MixRepT V d) (K : List (TKey V d)) : MixRepT V d :=
  ⟨m.len, m.coef, fun i => restrictL (m.comp i) K⟩

theorem admissible_mixRestrictL {m : MixRepT V d} (hm : m.Admissible) (K : List (TKey V d)) :
    (mixRestrictL m K).Admissible := fun i => admissible_restrictL (hm i) K

theorem gauge_mixRestrictL (m : MixRepT V d) (K : List (TKey V d)) :
    (mixRestrictL m K).gauge = m.gauge := rfl

theorem eval_mixRestrictL (P : DirectedProblem V d) (𝔗 : PublicTable V d) {t : ℕ}
    (m : MixRepT V d) {K : List (TKey V d)} (hK : ∀ κ ∈ effKeys P 𝔗 t, κ ∈ K) {t' : ℕ}
    (ht : t' ≤ t) (w : Word d t') : (mixRestrictL m K).eval P 𝔗 t' w = m.eval P 𝔗 t' w := by
  unfold MixRepT.eval
  exact Finset.sum_congr rfl fun i _ => by
    rw [show (mixRestrictL m K).comp i = restrictL (m.comp i) K from rfl,
      eval_restrictL P 𝔗 _ hK ht w]
    rfl

/-- **The level-`t` norm of `CompressSpecT` is unchanged by the restriction** (`hd`-tree of `P`). -/
theorem levelNormSq_mixRestrictL (hd : 2 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {t : ℕ} (f : Fn d) (m : MixRepT V d) {K : List (TKey V d)}
    (hK : ∀ κ ∈ effKeys P 𝔗 t, κ ∈ K) :
    (P.toTree hd).levelNormSq (f - (mixRestrictL m K).eval P 𝔗) t =
      (P.toTree hd).levelNormSq (f - m.eval P 𝔗) t :=
  AlgT.levelNormSq_congr _ fun w => by
    simp only [Pi.sub_apply]
    rw [eval_mixRestrictL P 𝔗 m hK le_rfl w]

end RestrictEval

end LOT

end CritFPTAS
