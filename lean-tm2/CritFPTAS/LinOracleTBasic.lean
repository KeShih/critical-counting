import CritFPTAS.LinOracleTKeys

/-!
# SPEC-LINORACLE, part 1: generic facts about layered objectives

Design: `formalization/reports/LO-design.md` (part B, nodes B0–B2).

* **B0a `valT_intertwine`** (proved).  If a bounded operator `π : E' → E` intertwines two key-space
  families (`π ∘ M' κ = M κ ∘ π`), maps `u'` to `u`, and `v'` is the pull-back of `v`
  (`⟪v', y⟫ = ⟪v, π y⟫`), the two objective values agree.  It covers isometric changes of
  coordinates (reindexing) and the block-triangular dilations of `LinOracleTDil`.
* **B0b `abs_valT_sub_le`** (proved).  Lipschitz bound: for unit data that are `ε`-close in every key
  operator and both endpoints, `|valT − valT'| ≤ (t+2)·ε·bound o t` (algorithm.md §4.1,
  "Telescoping … give linear objective error").
* **B0c `bound_le_pow`** (proved).  `bound o t ≤ 8^{size o·(t+1)}`: the coefficient bound `B₀` of
  §4.1 "has polynomial logarithm".
* **B0d homogeneity** (proved; not used by the existence proof, recorded for the ellipsoid stage):
  `valT_smul` (`valT (c • M) = c^t · valT M`), `unitData_inv_smul`, `abs_valT_sub_inv_smul_le`
  (rescaling data with `‖M κ‖ ≤ s`, `s ≥ 1`, to unit data costs at most `(s^t − 1)·bound o t`).
* **B1 `merge`** — merging the entries with equal keys (cores of equal keys add; all entries with one
  key have one time, so they sit on one layer).  `merge_nodup`, `merge_length_le`, `merge_r`
  (proved); **`valT_merge`** (proved): the value is unchanged for all data; `optT_merge` (proved
  from it).  This makes `ObjRepT.exists_euclid_near_optT` (AlgTSDP, which needs distinct keys) available
  for every objective.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace LOT

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## B0a Intertwining -/

section Intertwine

variable {m r : ℕ}
variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E']

theorem agg_intertwine (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ)
    (π : E' →L[ℝ] E) (A : ℕ → Fin m → E →L[ℝ] E) (A' : ℕ → Fin m → E' →L[ℝ] E') (u : E)
    (u' : E') (hA : ∀ j i, π ∘L A' j i = A j i ∘L π) (hu : π u' = u) :
    ∀ j p, π (agg C f A' u' j p) = agg C f A u j p
  | 0, p => by simp only [agg, map_smul, hu]
  | j + 1, p => by
    simp only [agg, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← ContinuousLinearMap.comp_apply, hA, ContinuousLinearMap.comp_apply,
      agg_intertwine C f π A A' u u' hA hu j q]

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **B0a (proved): intertwined key-space data have the same objective value.** -/
theorem valT_intertwine (o : ObjRepT V d) (t : ℕ) (π : E' →L[ℝ] E)
    {M : TKey V d → E →L[ℝ] E} {M' : TKey V d → E' →L[ℝ] E'} {u v : E} {u' v' : E'}
    (hM : ∀ κ, π ∘L M' κ = M κ ∘L π) (hu : π u' = u) (hv : ∀ y, ⟪v', y⟫ = ⟪v, π y⟫) :
    o.valT t M' u' v' = o.valT t M u v := by
  unfold ObjRepT.valT mpObjective
  rw [hv, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, agg_intertwine o.cores o.fR π (o.keyOps M) (o.keyOps M') u u'
    (fun _ i => hM _) hu t p]

end Intertwine

/-! ## B0b Lipschitz bound -/

section Lipschitz

variable {m r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_agg_sub_le (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ)
    (A A' : ℕ → Fin m → E →L[ℝ] E) {u u' : E} (hu : ‖u‖ ≤ 1) (hA : ∀ j i, ‖A j i‖ ≤ 1)
    (hA' : ∀ j i, ‖A' j i‖ ≤ 1) {ε : ℝ} (huu : ‖u - u'‖ ≤ ε)
    (hAA : ∀ j i, ‖A j i - A' j i‖ ≤ ε) :
    ∀ j p, ‖agg C f A u j p - agg C f A' u' j p‖ ≤ ((j : ℝ) + 1) * ε * absAgg C f j p
  | 0, p => by
    simp only [agg, absAgg, ← smul_sub, norm_smul, Real.norm_eq_abs, Nat.cast_zero, zero_add,
      one_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right huu (abs_nonneg _)
  | j + 1, p => by
    have hε : 0 ≤ ε := (norm_nonneg _).trans huu
    simp only [agg, absAgg]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hx := norm_agg_le C f A hu hA j q
    have hd := norm_agg_sub_le C f A A' hu hA hA' huu hAA j q
    have key : ‖A j i (agg C f A u j q) - A' j i (agg C f A' u' j q)‖ ≤
        ((((j + 1 : ℕ) : ℝ)) + 1) * ε * absAgg C f j q := by
      have e : A j i (agg C f A u j q) - A' j i (agg C f A' u' j q) =
          (A j i - A' j i) (agg C f A u j q) +
            A' j i (agg C f A u j q - agg C f A' u' j q) := by
        rw [_root_.sub_apply, map_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(A j i - A' j i) (agg C f A u j q)‖ ≤ ε * absAgg C f j q :=
        ((A j i - A' j i).le_opNorm _).trans (mul_le_mul (hAA j i) hx (norm_nonneg _) hε)
      have h2 : ‖A' j i (agg C f A u j q - agg C f A' u' j q)‖ ≤
          ((j : ℝ) + 1) * ε * absAgg C f j q :=
        ((A' j i).le_opNorm _).trans (by
          calc ‖A' j i‖ * ‖agg C f A u j q - agg C f A' u' j q‖ ≤
              1 * (((j : ℝ) + 1) * ε * absAgg C f j q) :=
                mul_le_mul (hA' j i) hd (norm_nonneg _) zero_le_one
            _ = _ := one_mul _)
      have hc : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
      rw [hc]
      nlinarith [absAgg_nonneg C f j q]
    calc |C j i p q| * ‖A j i (agg C f A u j q) - A' j i (agg C f A' u' j q)‖
        ≤ |C j i p q| * ((((j + 1 : ℕ) : ℝ) + 1) * ε * absAgg C f j q) :=
          mul_le_mul_of_nonneg_left key (abs_nonneg _)
      _ = (((j + 1 : ℕ) : ℝ) + 1) * ε * (|C j i p q| * absAgg C f j q) := by ring

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **B0b (proved): Lipschitz bound for layered objectives.**  For unit data `(u, v, M)` and
`(u', v', M')` that are `ε`-close in both endpoints and in every key operator,
`|valT M u v − valT M' u' v'| ≤ (t+2)·ε·bound o t`. -/
theorem abs_valT_sub_le (o : ObjRepT V d) (t : ℕ) {u v u' v' : E}
    {M M' : TKey V d → E →L[ℝ] E} (h : UnitData u v M) (h' : UnitData u' v' M') {ε : ℝ}
    (hu : ‖u - u'‖ ≤ ε) (hv : ‖v - v'‖ ≤ ε) (hM : ∀ κ, ‖M κ - M' κ‖ ≤ ε) :
    |o.valT t M u v - o.valT t M' u' v'| ≤ ((t : ℝ) + 2) * ε * o.bound t := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hu
  unfold ObjRepT.valT mpObjective
  set Z := ∑ p, o.eR p • agg o.cores o.fR (o.keyOps M) u t p with hZ
  set Z' := ∑ p, o.eR p • agg o.cores o.fR (o.keyOps M') u' t p with hZ'
  have hBnn : 0 ≤ o.bound t :=
    Finset.sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (absAgg_nonneg _ _ _ _)
  have hZb : ‖Z‖ ≤ o.bound t := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_agg_le _ _ _ h.1 (fun _ _ => h.2.2 _) t p)
      (abs_nonneg _)
  have hZZ : ‖Z - Z'‖ ≤ ((t : ℝ) + 1) * ε * o.bound t := by
    rw [hZ, hZ', ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold ObjRepT.bound
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have := norm_agg_sub_le o.cores o.fR (o.keyOps M) (o.keyOps M') h.1 (fun _ _ => h.2.2 _)
      (fun _ _ => h'.2.2 _) hu (fun _ _ => hM _) t p
    calc |o.eR p| * ‖agg o.cores o.fR (o.keyOps M) u t p -
          agg o.cores o.fR (o.keyOps M') u' t p‖
        ≤ |o.eR p| * (((t : ℝ) + 1) * ε * absAgg o.cores o.fR t p) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = ((t : ℝ) + 1) * ε * (|o.eR p| * absAgg o.cores o.fR t p) := by ring
  have e : ⟪v, Z⟫ - ⟪v', Z'⟫ = ⟪v - v', Z⟫ + ⟪v', Z - Z'⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : |⟪v - v', Z⟫| ≤ ε * o.bound t :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hv hZb (norm_nonneg _) hε)
  have h2 : |⟪v', Z - Z'⟫| ≤ ((t : ℝ) + 1) * ε * o.bound t :=
    (abs_real_inner_le_norm _ _).trans (by
      calc ‖v'‖ * ‖Z - Z'‖ ≤ 1 * (((t : ℝ) + 1) * ε * o.bound t) :=
            mul_le_mul h'.2.1 hZZ (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
  nlinarith

end Lipschitz

/-! ## B0d Homogeneity (rescaling near-contractions)

Not used by the existence proof; recorded for the later ellipsoid stage (LO-design.md §B.7(1)):
an extraction that only gives `‖M κ‖ ≤ s` with `s ≥ 1` is rescaled to the unit data `s⁻¹ • M`,
and the value moves by at most `(s^t − 1)·bound o t`. -/

section Homogeneity

variable {m r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem agg_smul (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ)
    (A : ℕ → Fin m → E →L[ℝ] E) (u : E) (c : ℝ) :
    ∀ j p, agg C f (fun j i => c • A j i) u j p = c ^ j • agg C f A u j p
  | 0, p => by simp only [agg, pow_zero, one_smul]
  | j + 1, p => by
    simp only [agg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    rw [_root_.smul_apply, agg_smul C f A u c j q, map_smul, smul_smul, smul_smul,
      smul_smul, pow_succ]
    congr 1
    ring

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Homogeneity (proved)**: scaling every key operator by `c` scales the value after `t` layers
by `c^t` (each layer applies one key operator). -/
theorem valT_smul (o : ObjRepT V d) (t : ℕ) (c : ℝ) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    o.valT t (fun κ => c • M κ) u v = c ^ t * o.valT t M u v := by
  unfold ObjRepT.valT mpObjective
  have hk : o.keyOps (fun κ => c • M κ) = fun j i => c • o.keyOps M j i := rfl
  rw [hk]
  simp only [agg_smul, smul_smul, mul_comm (o.eR _) (c ^ t)]
  simp only [← smul_smul, ← Finset.smul_sum, real_inner_smul_right]

/-- Rescaled near-contraction data are unit data. -/
theorem unitData_inv_smul {u v : E} {M : TKey V d → E →L[ℝ] E} {s : ℝ} (hs : 1 ≤ s)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hM : ∀ κ, ‖M κ‖ ≤ s) :
    UnitData u v (fun κ => s⁻¹ • M κ) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  refine ⟨hu, hv, fun κ => ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0)]
  calc s⁻¹ * ‖M κ‖ ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left (hM κ) (inv_pos.2 hs0).le
    _ = 1 := inv_mul_cancel₀ hs0.ne'

/-- **Rescaling loss (proved)**: if `‖u‖, ‖v‖ ≤ 1` and `‖M κ‖ ≤ s` for every key, `s ≥ 1`, then the
unit data `s⁻¹ • M` have value within `(s^t − 1)·bound o t` of the value of `M`. -/
theorem abs_valT_sub_inv_smul_le (o : ObjRepT V d) (t : ℕ) {u v : E}
    {M : TKey V d → E →L[ℝ] E} {s : ℝ} (hs : 1 ≤ s) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hM : ∀ κ, ‖M κ‖ ≤ s) :
    |o.valT t M u v - o.valT t (fun κ => s⁻¹ • M κ) u v| ≤ (s ^ t - 1) * o.bound t := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hU := unitData_inv_smul (V := V) (d := d) hs hu hv hM
  have hB := o.abs_valT_le t hU
  have hback : (fun κ => s • (fun κ => s⁻¹ • M κ) κ) = M := by
    funext κ; rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have h1 : o.valT t M u v = s ^ t * o.valT t (fun κ => s⁻¹ • M κ) u v := by
    conv_lhs => rw [← hback]
    exact valT_smul o t s _ u v
  have hst : 0 ≤ s ^ t - 1 := sub_nonneg.2 (one_le_pow₀ hs)
  rw [h1, show s ^ t * o.valT t (fun κ => s⁻¹ • M κ) u v - o.valT t (fun κ => s⁻¹ • M κ) u v =
      (s ^ t - 1) * o.valT t (fun κ => s⁻¹ • M κ) u v by ring, abs_mul, abs_of_nonneg hst]
  exact mul_le_mul_of_nonneg_left hB hst

end Homogeneity

/-! ## B0c The coefficient bound has polynomial logarithm -/

section Bound

/-- Every rational is bounded by `2^{sizeQ}` in absolute value. -/
theorem abs_le_two_pow_sizeQ (q : ℚ) : |(q : ℝ)| ≤ (2 : ℝ) ^ sizeQ q := by
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have h1 : |q| ≤ (q.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    have hc : ((q.num.natAbs : ℕ) : ℚ) = |(q.num : ℚ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [abs_div, Nat.abs_cast, hc]
    exact div_le_self (abs_nonneg _) hden
  have h2 : q.num.natAbs < 2 ^ sizeQ q := by
    have := Nat.lt_size_self q.num.natAbs
    refine lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold sizeQ; omega
  have h3 : |q| ≤ (2 : ℚ) ^ sizeQ q := h1.trans (by exact_mod_cast h2.le)
  have : |(q : ℝ)| = ((|q| : ℚ) : ℝ) := by push_cast; rfl
  rw [this]
  exact_mod_cast h3

variable {V : Type*} [DecidableEq V] {d : ℕ}

theorem sizeQ_f_le (o : ObjRepT V d) (i : Fin o.r) : sizeQ (o.f i) ≤ o.size := by
  have : sizeQ (o.f i) + sizeQ (o.e i) ≤ ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) :=
    Finset.single_le_sum (f := fun i => sizeQ (o.f i) + sizeQ (o.e i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  unfold ObjRepT.size; omega

theorem sizeQ_e_le (o : ObjRepT V d) (i : Fin o.r) : sizeQ (o.e i) ≤ o.size := by
  have : sizeQ (o.f i) + sizeQ (o.e i) ≤ ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) :=
    Finset.single_le_sum (f := fun i => sizeQ (o.f i) + sizeQ (o.e i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  unfold ObjRepT.size; omega

theorem sizeQ_core_le (o : ObjRepT V d) (i : Fin o.ent.length) (p q : Fin o.r) :
    sizeQ ((o.ent.get i).2 p q) ≤ o.size := by
  set e := o.ent.get i
  have h1 : sizeQ (e.2 p q) ≤ ∑ q', sizeQ (e.2 p q') :=
    Finset.single_le_sum (f := fun q' => sizeQ (e.2 p q')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ q)
  have h2 : ∑ q', sizeQ (e.2 p q') ≤ ∑ p', ∑ q', sizeQ (e.2 p' q') :=
    Finset.single_le_sum (f := fun p' => ∑ q', sizeQ (e.2 p' q')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)
  have h3 : e.1.size + ∑ p', ∑ q', sizeQ (e.2 p' q') ≤
      (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ _))
  unfold ObjRepT.size; omega

theorem abs_cores_le (o : ObjRepT V d) (j : ℕ) (i : Fin o.ent.length) (p q : Fin o.r) :
    |o.cores j i p q| ≤ (2 : ℝ) ^ o.size := by
  unfold ObjRepT.cores
  split_ifs
  · simp only [Matrix.map_apply]
    exact (abs_le_two_pow_sizeQ _).trans (pow_le_pow_right₀ (by norm_num) (sizeQ_core_le o i p q))
  · simp only [Matrix.zero_apply, abs_zero]; positivity

theorem absAgg_le (o : ObjRepT V d) : ∀ j p,
    absAgg o.cores o.fR j p ≤ (2 : ℝ) ^ o.size * ((o.ent.length : ℝ) * o.r * 2 ^ o.size) ^ j
  | 0, p => by
    simp only [absAgg, ObjRepT.fR, pow_zero, mul_one]
    exact (abs_le_two_pow_sizeQ _).trans (pow_le_pow_right₀ (by norm_num) (sizeQ_f_le o p))
  | j + 1, p => by
    simp only [absAgg]
    calc ∑ i, ∑ q, |o.cores j i p q| * absAgg o.cores o.fR j q
        ≤ ∑ _i : Fin o.ent.length, ∑ _q : Fin o.r, (2 : ℝ) ^ o.size *
            ((2 : ℝ) ^ o.size * ((o.ent.length : ℝ) * o.r * 2 ^ o.size) ^ j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ =>
            mul_le_mul (abs_cores_le o j i p q) (absAgg_le o j q) (absAgg_nonneg _ _ _ _)
              (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **B0c (node, proved).**  Source: algorithm.md §4.1, "An upper bound `B₀ ≥ 1` on the sum of the absolute
values of the objective coefficients has polynomial logarithm, by summing products of matrix norm
bounds over letters."  Every stored rational `q` of `o` has `|q| < 2^{sizeQ q} ≤ 2^{size o}`, the
width and the entry count are `≤ size o`, so `absAgg_j ≤ 2^S (m r 2^S)^j` and
`bound ≤ r·4^S·(m r 2^S)^t ≤ 8^{S(t+1)}`. -/
theorem bound_le_pow (o : ObjRepT V d) (t : ℕ) :
    o.bound t ≤ (8 : ℝ) ^ (o.size * (t + 1)) := by
  set S := o.size
  have hr : (o.r : ℝ) ≤ 2 ^ S := by
    have : o.r ≤ S := by unfold S ObjRepT.size; omega
    exact_mod_cast this.trans (Nat.lt_two_pow_self).le
  have hm : (o.ent.length : ℝ) ≤ 2 ^ S := by
    have : o.ent.length ≤ S := by unfold S ObjRepT.size; omega
    exact_mod_cast this.trans (Nat.lt_two_pow_self).le
  have h0r : (0 : ℝ) ≤ o.r := Nat.cast_nonneg _
  have h0m : (0 : ℝ) ≤ o.ent.length := Nat.cast_nonneg _
  have hb : o.bound t ≤ o.r * ((2 : ℝ) ^ S * ((2 : ℝ) ^ S *
      ((o.ent.length : ℝ) * o.r * 2 ^ S) ^ t)) := by
    unfold ObjRepT.bound
    calc ∑ p, |o.eR p| * absAgg o.cores o.fR t p
        ≤ ∑ _p : Fin o.r, (2 : ℝ) ^ S * ((2 : ℝ) ^ S *
            ((o.ent.length : ℝ) * o.r * 2 ^ S) ^ t) :=
          Finset.sum_le_sum fun p _ => mul_le_mul
            ((abs_le_two_pow_sizeQ _).trans (pow_le_pow_right₀ (by norm_num) (sizeQ_e_le o p)))
            (absAgg_le o t p) (absAgg_nonneg _ _ _ _) (by positivity)
      _ = _ := by simp
  have h8 : (8 : ℝ) ^ S = 2 ^ S * 2 ^ S * 2 ^ S := by
    rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  have hmr : (o.ent.length : ℝ) * o.r * 2 ^ S ≤ 8 ^ S := by
    rw [h8]; gcongr
  have hr4 : (o.r : ℝ) * (2 ^ S * 2 ^ S) ≤ 8 ^ S := by
    rw [h8, mul_comm]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  calc o.bound t ≤ o.r * ((2 : ℝ) ^ S * ((2 : ℝ) ^ S *
        ((o.ent.length : ℝ) * o.r * 2 ^ S) ^ t)) := hb
    _ = (o.r * (2 ^ S * 2 ^ S)) * ((o.ent.length : ℝ) * o.r * 2 ^ S) ^ t := by ring
    _ ≤ 8 ^ S * (8 ^ S) ^ t := by
        gcongr
    _ = 8 ^ (S * (t + 1)) := by rw [← pow_succ', ← pow_mul]

end Bound

/-! ## B1 Merging duplicate keys -/

section ListAux

/-- A list sum regrouped by the fibres of `f`. -/
theorem list_sum_fiberwise {α β M : Type*} [DecidableEq β] [AddCommMonoid M] (f : α → β)
    (g : α → M) : ∀ L : List α,
    (L.map g).sum = ∑ b ∈ (L.map f).toFinset, ((L.filter fun a => decide (f a = b)).map g).sum
  | [] => by simp
  | a :: L => by
    have ih := list_sum_fiberwise f g L
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, List.filter_cons]
    by_cases h : f a ∈ (L.map f).toFinset
    · rw [Finset.insert_eq_of_mem h]
      have : ∀ b ∈ (L.map f).toFinset,
          ((if decide (f a = b) = true then a :: L.filter (fun a => decide (f a = b))
            else L.filter (fun a => decide (f a = b))).map g).sum =
          (if f a = b then g a else 0) + ((L.filter fun a => decide (f a = b)).map g).sum := by
        intro b _
        by_cases hb : f a = b <;> simp [hb]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos h, ih]
    · rw [Finset.sum_insert h]
      have h0 : L.filter (fun x => decide (f x = f a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hfx
        simp only [decide_eq_true_eq] at hfx
        exact h (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hfx⟩))
      have : ∀ b ∈ (L.map f).toFinset,
          ((if decide (f a = b) = true then a :: L.filter (fun a => decide (f a = b))
            else L.filter (fun a => decide (f a = b))).map g).sum =
          ((L.filter fun a => decide (f a = b)).map g).sum := by
        intro b hb
        have : f a ≠ b := fun e => h (e ▸ hb)
        simp [this]
      rw [Finset.sum_congr rfl this, ← ih]
      simp [h0]

theorem sum_fin_get {α M : Type*} [AddCommMonoid M] (L : List α) (g : α → M) :
    ∑ i : Fin L.length, g (L.get i) = (L.map g).sum := by
  rw [← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get L]
  rw [List.map_ofFn]
  rfl

/-- additivity of a function of the core along a list sum -/
theorem map_list_sum_snd {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N) :
    ∀ L : List (α × M), φ ((L.map Prod.snd).sum) = (L.map fun e => φ e.2).sum
  | [] => by simp
  | a :: L => by simp [map_list_sum_snd φ L]

end ListAux

namespace ObjMerge

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **B1: merge the entries with equal keys**: one entry per distinct key (in order of first
occurrence, `List.dedup`), whose core is the sum of the cores of that key. -/
def merge (o : ObjRepT V d) : ObjRepT V d where
  r := o.r
  ent := (o.ent.map Prod.fst).dedup.map fun κ =>
    (κ, ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum)
  f := o.f
  e := o.e

theorem merge_r (o : ObjRepT V d) : (merge o).r = o.r := rfl

/-- **B1 (proved): the merged objective has distinct keys.** -/
theorem merge_nodup (o : ObjRepT V d) : ((merge o).ent.map Prod.fst).Nodup := by
  show (((o.ent.map Prod.fst).dedup.map fun κ =>
    ((κ, ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum) :
      TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)).map Prod.fst).Nodup
  rw [List.map_map]
  have : (Prod.fst ∘ fun κ => ((κ, ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum) :
      TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)) = id := rfl
  rw [this, List.map_id]
  exact List.nodup_dedup _

/-- **B1 (proved): merging does not increase the number of entries.** -/
theorem merge_length_le (o : ObjRepT V d) : (merge o).ent.length ≤ o.ent.length := by
  simp only [merge, List.length_map]
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

/-- **B1 (node, proved): merging does not change the value, for all data.**  Source: ALGT-design.md §4,
"Implementations must merge duplicate keys first, which is exact: cores of equal keys add."  Proof
plan: at layer `j` the step of `agg` is `∑_i g(entry i)` with
`g(κ, C) = ∑_q [κ.1 = j] C_{pq} • M κ (X_q)`, additive in `C` for fixed `κ`; regroup the sum over
entries by key (`List.sum_toFinset` on the deduplicated key list). -/
theorem valT_merge (o : ObjRepT V d) (t : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (merge o).valT t M u v = o.valT t M u v := by
  classical
  -- the layer step as a function of one entry, additive in the core
  let step : ℕ → (Fin o.r → E) → Fin o.r → TKey V d → Matrix (Fin o.r) (Fin o.r) ℚ →+ E :=
    fun j X p κ =>
      { toFun := fun C => ∑ q, (if κ.1 = j then ((C p q : ℚ) : ℝ) else 0) • M κ (X q)
        map_zero' := by simp
        map_add' := fun C C' => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> simp [add_smul] }
  have hstep : ∀ (o' : ObjRepT V d) (hr : o'.r = o.r) (j : ℕ) (X : Fin o'.r → E) (p : Fin o'.r),
      ∑ i, ∑ q, o'.cores j i p q • o'.keyOps M j i (X q) =
        (o'.ent.map fun e => ∑ q, (if e.1.1 = j then ((e.2 p q : ℚ) : ℝ) else 0) •
          M e.1 (X q)).sum := by
    intro o' _ j X p
    rw [← sum_fin_get o'.ent (fun e => ∑ q, (if e.1.1 = j then ((e.2 p q : ℚ) : ℝ) else 0) •
          M e.1 (X q))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [ObjRepT.cores, ObjRepT.keyOps]
    split_ifs <;> simp
  have hagg : ∀ j p, agg (merge o).cores (merge o).fR ((merge o).keyOps M) u j p =
      agg o.cores o.fR (o.keyOps M) u j p := by
    intro j
    induction j with
    | zero => intro p; rfl
    | succ j ih =>
      intro p
      simp only [agg, ih]
      set X := agg o.cores o.fR (o.keyOps M) u j
      refine (hstep (merge o) rfl j X p).trans (Eq.trans ?_ (hstep o rfl j X p).symm)
      let g : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ → E := fun e => step j X p e.1 e.2
      show (((o.ent.map Prod.fst).dedup.map fun κ =>
          ((κ, ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum) :
            TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ)).map g).sum = (o.ent.map g).sum
      have hd : ((o.ent.map Prod.fst).dedup).toFinset = (o.ent.map Prod.fst).toFinset := by
        ext x; simp [List.mem_dedup]
      rw [List.map_map, list_sum_fiberwise Prod.fst g o.ent,
        ← List.sum_toFinset _ (List.nodup_dedup _), hd]
      refine Finset.sum_congr rfl fun κ _ => ?_
      show step j X p κ ((o.ent.filter fun e => decide (e.1 = κ)).map Prod.snd).sum = _
      rw [map_list_sum_snd (step j X p κ)]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := (List.mem_filter.1 he).2
      simp only [decide_eq_true_eq] at this
      simp only [g, this]
  unfold ObjRepT.valT mpObjective
  simp only [hagg]
  rfl

/-- The merged objective has the same unit values. -/
theorem unitVals_merge (o : ObjRepT V d) (t : ℕ) : (merge o).unitVals t = o.unitVals t := by
  ext x
  constructor
  · rintro ⟨E, hE, hI, u, v, M, h, rfl⟩
    exact ⟨E, hE, hI, u, v, M, h, valT_merge o t M u v⟩
  · rintro ⟨E, hE, hI, u, v, M, h, rfl⟩
    exact ⟨E, hE, hI, u, v, M, h, (valT_merge o t M u v).symm⟩

/-- **B1 (proved from `valT_merge`): the merged objective has the same optimum.** -/
theorem optT_merge (o : ObjRepT V d) (t : ℕ) : (merge o).optT t = o.optT t := by
  unfold ObjRepT.optT
  rw [unitVals_merge]

end ObjMerge

end LOT

end CritFPTAS
