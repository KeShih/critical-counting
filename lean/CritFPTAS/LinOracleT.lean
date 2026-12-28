import CritFPTAS.LinOracleTRep

/-!
# SPEC-LINORACLE: `LinOracleSpecT` is satisfiable

Design: `formalization/reports/LO-design.md`.  Inventory node SPEC-LINORACLE.

**Targets.**
* **`exists_good_near_optT`** (the mathematical content; an existence theorem over *data*, with an
  explicit size bound and the exponent `loExp = 24` fixed before all inputs): for every layered
  objective `o`, level `t` and rational `η > 0` there is an admissible rational mixture `y` of gauge
  `≤ 1` with `optT o t − η ≤ valRep o t y` and `size y ≤ (size o + t + ⌈1/η⌉ + 2)^24`.
* **`linOracleSpecT_linOracleMin`**: the fixed (noncomputable) procedure `linOracleMin` — an
  accurate output of minimal size, `Nat.find` — meets `LinOracleSpecT` (N0 pattern of
  `IntegT4.contactIntSpecT_of_exists`; `LinOracleSpecT` has no cost clause).  This is an
  existence result: `linOracleMin` is not the polynomial-time SDP oracle of §4.1, and no running
  time is proved.
* `exists_linOracleSpecT`: `∃ linOracle, LinOracleSpecT linOracle` — exactly the hypothesis
  `LinOracleSpecT linOracle` of `proposition_accuracy_of_approxHypT` (`Proposition.lean`), for every
  `d` (the spec has the single implicit argument `d`).

**Proof (assembly, checked here).**  `o' = merge o` has distinct keys and the same values (B1); by
`exists_euclid_near_optT` (AlgTSDP, exactness of the layered Gram program) real unit data
`(u, v, M)` on `EuclideanSpace ℝ (Option (Fin m' × Fin r))` reach `optT − η/2`; B3
(`exists_ratRep_close`) gives an admissible certified rational product whose value is that of unit
data `1/K`-close to `(u, v, M)`; the Lipschitz bound B0b with the coefficient bound B0c
(`bound ≤ 8^{S(t+1)}`) and `K = loK S t η = 2(t+2)8^{S(t+1)}⌈1/η⌉` lose at most `η/2`; the size
is `3 + loRepSize … ≤ (S + t + ⌈1/η⌉ + 2)^24` (B5 `loSize_le`).

**Nodes (statements frozen in round 1; all proved, no `sorry` in the five modules):** B0c
`bound_le_pow`, B1 `valT_merge` (LinOracleTBasic); B3.1 `exists_round_contr`, B3.2
`contrCertI_dil`, B3.3 `dil_sizeQ_le`, B3.4 `exists_vecRound` (LinOracleTDil); B5 `loSize_le`
(here).  Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace LOT

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## Parameters -/

/-- The closeness parameter `K = 2(t+2)·8^{S(t+1)}·⌈1/η⌉`: with `bound ≤ 8^{S(t+1)}` the Lipschitz
loss `(t+2)·bound/K` is at most `η/2`. -/
def loK (S t : ℕ) (η : ℚ) : ℕ := 2 * (t + 2) * 8 ^ (S * (t + 1)) * ⌈η⁻¹⌉₊

/-- **The exponent of `LinOracleSpecT`**, fixed before every input. -/
def loExp : ℕ := 24

theorem one_le_loK (S t : ℕ) {η : ℚ} (hη : 0 < η) : 1 ≤ loK S t η := by
  unfold loK
  have h1 : 1 ≤ ⌈η⁻¹⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; exact inv_pos.2 hη)
  have h2 : 1 ≤ 8 ^ (S * (t + 1)) := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 2 * (t + 2) := by omega
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ 2 * (t + 2) * 8 ^ (S * (t + 1)) * ⌈η⁻¹⌉₊ := by gcongr

theorem two_mul_le_two_pow (k : ℕ) : 2 * (k + 1) ≤ 2 ^ (k + 1) := by
  have := Nat.lt_two_pow_self (n := k)
  rw [pow_succ]; omega

/-- **B5 (node, proved): the size arithmetic.**  With `X = S + t + ⌈1/η⌉ + 2 ≥ 2`, `m, r ≤ S` and
`n ≤ m r + 1`, so `n + 1 ≤ X²`: `K ≤ 2^{4X²}`, `gridN ≤ 2^{6X² + 3}`, the two `Nat.size` terms
of `bitBN` are `≤ 13X² + 8` and `≤ 12X² + 8`, so `bitB ≤ 25X² + 18` and `3·bitB + 1 ≤ 89X²`;
with `m + 1 ≤ X` and `n + n + n² + 1 ≤ 2X⁴`: `(m+1)(n + n + n² + 1)²(3·bitB + 1) ≤ 356X^{11}`,
hence `3 + loRepSize ≤ 360X^{11} ≤ X^{20} ≤ X^{24}` (LO-design.md §4). -/
theorem loSize_le (S m r t : ℕ) {η : ℚ} (hη : 0 < η) (hm : m ≤ S) (hr : r ≤ S) {n : ℕ}
    (hn : n ≤ m * r + 1) :
    3 + loRepSize S m n (loK S t η) ≤ (S + t + ⌈η⁻¹⌉₊ + 2) ^ loExp := by
  have hc : 1 ≤ ⌈η⁻¹⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; exact inv_pos.2 hη)
  have hK : loK S t η ≤ 2 ^ (4 * (S + t + ⌈η⁻¹⌉₊ + 2) ^ 2) := by
    unfold loK
    generalize ⌈η⁻¹⌉₊ = c at hc ⊢
    have h1 : 2 * (t + 2) ≤ 2 ^ (t + 2) := two_mul_le_two_pow (t + 1)
    have h2 : (8 : ℕ) ^ (S * (t + 1)) = 2 ^ (3 * (S * (t + 1))) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    have h3 : c ≤ 2 ^ c := (Nat.lt_two_pow_self).le
    have hexp : t + 2 + 3 * (S * (t + 1)) + c ≤ 4 * (S + t + c + 2) ^ 2 := by
      have : S * (t + 1) ≤ (S + t + c + 2) * (S + t + c + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    calc 2 * (t + 2) * 8 ^ (S * (t + 1)) * c
        ≤ 2 ^ (t + 2) * 2 ^ (3 * (S * (t + 1))) * 2 ^ c := by
          rw [h2]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3
      _ = 2 ^ (t + 2 + 3 * (S * (t + 1)) + c) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (4 * (S + t + c + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  generalize loK S t η = K at hK ⊢
  generalize ⌈η⁻¹⌉₊ = c at hc hK ⊢
  generalize hX : S + t + c + 2 = X at hK
  have hX2 : 2 ≤ X := by omega
  have hmr : m * r ≤ S * S := Nat.mul_le_mul hm hr
  have hn1 : n + 1 ≤ X ^ 2 := by
    have : (S + 2) * (S + 2) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hn2 : n + 1 ≤ 2 ^ (X ^ 2) := hn1.trans (Nat.lt_two_pow_self).le
  unfold loRepSize bitB bitBN
  have hG : gridN n K ≤ 2 ^ (6 * X ^ 2 + 3) := by
    unfold gridN
    calc 8 * (n + 1) ^ 2 * K ≤ 2 ^ 3 * (2 ^ (X ^ 2)) ^ 2 * 2 ^ (4 * X ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn2 2)) hK
      _ = 2 ^ (6 * X ^ 2 + 3) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  generalize gridN n K = G at hG ⊢
  have hG2 : G ^ 2 ≤ 2 ^ (12 * X ^ 2 + 6) := by
    calc G ^ 2 ≤ (2 ^ (6 * X ^ 2 + 3)) ^ 2 := Nat.pow_le_pow_left hG 2
      _ = 2 ^ (12 * X ^ 2 + 6) := by rw [← pow_mul]; ring_nf
  have hs1 : Nat.size ((2 * n + 2) * G ^ 2) ≤ 13 * X ^ 2 + 8 := by
    rw [Nat.size_le]
    have ha : 2 * n + 2 ≤ 2 ^ (X ^ 2 + 1) := by rw [pow_succ]; omega
    calc (2 * n + 2) * G ^ 2 ≤ 2 ^ (X ^ 2 + 1) * 2 ^ (12 * X ^ 2 + 6) := Nat.mul_le_mul ha hG2
      _ = 2 ^ (13 * X ^ 2 + 7) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (13 * X ^ 2 + 8) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hs2 : Nat.size (2 * G ^ 2) ≤ 12 * X ^ 2 + 8 := by
    rw [Nat.size_le]
    calc 2 * G ^ 2 ≤ 2 * 2 ^ (12 * X ^ 2 + 6) := Nat.mul_le_mul le_rfl hG2
      _ = 2 ^ (12 * X ^ 2 + 7) := by rw [← pow_succ']
      _ < 2 ^ (12 * X ^ 2 + 8) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  generalize Nat.size ((2 * n + 2) * G ^ 2) = s1 at hs1 ⊢
  generalize Nat.size (2 * G ^ 2) = s2 at hs2 ⊢
  have h4 : 4 ≤ X ^ 2 := by nlinarith
  have hX4 : 2 * X ^ 2 + 1 ≤ X ^ 4 := by nlinarith
  have hw : n + (n + n * n) + 1 ≤ 2 * X ^ 4 := by
    have hnX : n ≤ X ^ 2 := by omega
    have : n * n ≤ X ^ 2 * X ^ 2 := Nat.mul_le_mul hnX hnX
    nlinarith
  have hb3 : 3 * (s1 + s2 + 2) + 1 ≤ 89 * X ^ 2 := by omega
  have hm1 : m + 1 ≤ X := by omega
  have hmain : (m + 1) * (n + (n + n * n) + 1) ^ 2 * (3 * (s1 + s2 + 2) + 1) ≤
      X * (2 * X ^ 4) ^ 2 * (89 * X ^ 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hm1 (Nat.pow_le_pow_left hw 2)) hb3
  have hpow : X * (2 * X ^ 4) ^ 2 * (89 * X ^ 2) = 356 * X ^ 11 := by ring
  have h9 : 512 ≤ X ^ 9 := by
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ X ^ 9 := Nat.pow_le_pow_left hX2 9
  have hX1 : X ≤ X ^ 11 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hSX : S ≤ X := by omega

  unfold loExp
  calc 3 + (S + (m + 1) * (n + (n + n * n) + 1) ^ 2 * (3 * (s1 + s2 + 2) + 1))
      ≤ 3 + (X + 356 * X ^ 11) := by rw [← hpow]; omega
    _ ≤ 360 * X ^ 11 := by omega
    _ ≤ X ^ 9 * X ^ 11 := Nat.mul_le_mul_right _ (by omega)
    _ = X ^ 20 := by rw [← pow_add]
    _ ≤ X ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)


/-! ## The existence theorem -/

section Exists

variable {d : ℕ}

/-- **Accuracy of a candidate oracle output** (the first three clauses of `LinOracleSpecT`). -/
def LOAcc {V : Type} [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) (y : MixRepT V d) :
    Prop :=
  y.Admissible ∧ y.gauge ≤ 1 ∧ o.optT t - η₀ ≤ o.valRep t y

theorem r_le_size {V : Type} [DecidableEq V] (o : ObjRepT V d) : o.r ≤ o.size := by
  unfold ObjRepT.size; omega

theorem length_le_size {V : Type} [DecidableEq V] (o : ObjRepT V d) : o.ent.length ≤ o.size := by
  unfold ObjRepT.size; omega

/-- The Lipschitz loss at `K = loK S t η` is at most `η/2`. -/
theorem lipschitz_loss_le {V : Type} [DecidableEq V] (o : ObjRepT V d) (t : ℕ) {η : ℚ}
    (hη : 0 < η) :
    ((t : ℝ) + 2) * (1 / (loK o.size t η : ℝ)) * o.bound t ≤ (η : ℝ) / 2 := by
  have hB := bound_le_pow o t
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  set c : ℕ := ⌈η⁻¹⌉₊ with hc
  have hc1 : (η : ℝ)⁻¹ ≤ (c : ℝ) := by
    have : (η⁻¹ : ℚ) ≤ (c : ℚ) := Nat.le_ceil _
    exact_mod_cast this
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le (inv_pos.2 hηr) hc1
  have hP : (0 : ℝ) < (8 : ℝ) ^ (o.size * (t + 1)) := by positivity
  have hK : ((loK o.size t η : ℕ) : ℝ) = 2 * ((t : ℝ) + 2) * (8 : ℝ) ^ (o.size * (t + 1)) * c := by
    unfold loK; push_cast; ring
  rw [hK]
  have ht : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  calc ((t : ℝ) + 2) * (1 / (2 * ((t : ℝ) + 2) * (8 : ℝ) ^ (o.size * (t + 1)) * c)) * o.bound t
      ≤ ((t : ℝ) + 2) * (1 / (2 * ((t : ℝ) + 2) * (8 : ℝ) ^ (o.size * (t + 1)) * c)) *
          (8 : ℝ) ^ (o.size * (t + 1)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 1 / (2 * c) := by field_simp
    _ ≤ (η : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1 ≤ (η : ℝ) * c := by
          calc (1 : ℝ) = (η : ℝ) * (η : ℝ)⁻¹ := (mul_inv_cancel₀ hηr.ne').symm
            _ ≤ (η : ℝ) * c := mul_le_mul_of_nonneg_left hc1 hηr.le
        linarith

/-- **SPEC-LINORACLE, the mathematical content (assembled from the nodes).**  For every layered
objective `o`, level `t` and rational `η > 0` there is an admissible rational mixture of gauge
`≤ 1` whose value is within `η` of the defined optimum `optT o t`, of size
`≤ (size o + t + ⌈1/η⌉ + 2)^24`. -/
theorem exists_good_near_optT {V : Type} [DecidableEq V] (o : ObjRepT V d) (t : ℕ) {η : ℚ}
    (hη : 0 < η) :
    ∃ y : MixRepT V d, LOAcc o t η y ∧ y.size ≤ (o.size + t + ⌈η⁻¹⌉₊ + 2) ^ loExp := by
  classical
  have hnd := ObjMerge.merge_nodup o
  obtain ⟨u, v, M, hU, hlt⟩ :=
    (ObjMerge.merge o).exists_euclid_near_optT hnd t (ε := (η : ℝ) / 2) (by positivity)
  obtain ⟨c, u', v', M', hc, hU', hu, hv, hM, hval, hsize⟩ :=
    exists_ratRep_close o t hU (one_le_loK o.size t hη)
  have hlip := (abs_valT_sub_le o t hU hU' hu hv hM).trans (lipschitz_loss_le o t hη)
  have hm1 : (ObjMerge.merge o).valT t M u v = o.valT t M u v := ObjMerge.valT_merge o t M u v
  have hm2 : (ObjMerge.merge o).optT t = o.optT t := ObjMerge.optT_merge o t
  have hval1 : o.valRep t (MixRepT.single 1 c) = o.valT t c.ops (ratVec c.u) (ratVec c.v) := by
    show ∑ _j : Fin 1, ((1 : ℚ) : ℝ) * o.valT t c.ops (ratVec c.u) (ratVec c.v) = _
    simp
  refine ⟨MixRepT.single 1 c, ⟨MixRepT.single_admissible 1 hc, ?_, ?_⟩, ?_⟩
  · rw [MixRepT.gauge_single]; norm_num
  · rw [hval1, hval]
    have := (abs_le.1 hlip).2
    rw [hm1, hm2] at hlt
    linarith
  · have hs : (MixRepT.single 1 c).size = 3 + c.size := by
      show 1 + ∑ _i : Fin 1, (sizeQ (1 : ℚ) + c.size) = 3 + c.size
      simp only [Finset.univ_unique, Finset.sum_singleton, CriticalCounting.Ising.Cost.sizeQ_one]
      omega
    have hn : Fintype.card (Option (Fin (ObjMerge.merge o).ent.length × Fin (ObjMerge.merge o).r))
        ≤ o.ent.length * o.r + 1 := by
      rw [ObjRepT.card_option_prod]
      have := ObjMerge.merge_length_le o
      have h2 : (ObjMerge.merge o).ent.length * (ObjMerge.merge o).r ≤ o.ent.length * o.r :=
        Nat.mul_le_mul this (le_of_eq (ObjMerge.merge_r o))
      omega
    rw [hs]
    exact (Nat.add_le_add_left hsize 3).trans (loSize_le o.size o.ent.length o.r t hη
      (length_le_size o) (r_le_size o) hn)

end Exists

/-! ## The procedure and the specification -/

section Spec

variable {d : ℕ}

open Classical in
/-- **The minimal-size linear oracle**: an accurate output (`LOAcc`) of minimal size, if one exists
(otherwise the empty mixture).  It is a fixed, noncomputable Lean definition (`Nat.find`,
`Classical.choose`), and nothing about its running time is claimed; `LinOracleSpecT` has no cost
clause.  The computable polynomial-time oracle of §4.1 (ellipsoid method on the layered Gram
program with rational precision; inventory nodes LINORACLE-COMPUTABLE, SDP-EXACT, SDP-PREC) belongs
to the cost stage. -/
noncomputable def linOracleMin : LinOracleProcT d := fun V _ _ o t η₀ =>
  if h : ∃ n : ℕ, ∃ y : MixRepT V d, LOAcc o t η₀ y ∧ y.size = n then
    Classical.choose (Nat.find_spec h)
  else MixRepT.zero

open Classical in
/-- **SPEC-LINORACLE target: `linOracleMin` meets `LinOracleSpecT`**, with the exponent `loExp`
(N0 pattern: the minimal accurate output is no larger than the witness of `exists_good_near_optT`). -/
theorem linOracleSpecT_linOracleMin : LinOracleSpecT (linOracleMin (d := d)) := by
  refine ⟨loExp, fun V _ _ o t η₀ hη => ?_⟩
  obtain ⟨y, hacc, hsz⟩ := exists_good_near_optT o t hη
  have hex : ∃ n : ℕ, ∃ y : MixRepT V d, LOAcc o t η₀ y ∧ y.size = n := ⟨_, y, hacc, rfl⟩
  have key : LOAcc o t η₀ (linOracleMin V o t η₀) ∧ (linOracleMin V o t η₀).size ≤ y.size := by
    unfold linOracleMin
    rw [dif_pos hex]
    obtain ⟨hA, hS⟩ := Classical.choose_spec (Nat.find_spec hex)
    exact ⟨hA, by rw [hS]; exact Nat.find_min' hex ⟨y, hacc, rfl⟩⟩
  exact ⟨key.1.1, key.1.2.1, key.1.2.2, key.2.trans hsz⟩

/-- **`LinOracleSpecT` is satisfiable** (for every `d`). -/
theorem exists_linOracleSpecT : ∃ linOracle : LinOracleProcT d, LinOracleSpecT linOracle :=
  ⟨linOracleMin, linOracleSpecT_linOracleMin⟩

end Spec

end LOT

end CritFPTAS
