import CritFPTAS.klakitDefsEnum
import CriticalCounting.Walks.Cost.HCBase

/-!
# klakit node `effKeysAtLM_time_le` (time of one layer of keys)

Frozen statement: `KEnumNodes.lean:80` (`CritFPTAS.KEnum.effKeysAtLM_time_le`, `section Darts`,
new in v1, sub-node of `effKeysListM_time_le` and `effKeysAtListM_time_le`; `(d : ℕ)` explicit);
design report `formalization/reports/KLA-design.md` §12.5–§12.6 (node 30).  Node-file convention
(§12.5): namespace `CritFPTAS.KEnum.N`, the skeleton's `open Finset` and `section Darts` variable
line, main theorem `effKeysAtLM_time_le` with the frozen statement verbatim, preceded (after the
node's own explicit `(d : ℕ)`, as in the PlanConvTest stub `stub_effKeysAtLM_time_le`) by one
explicit hypothesis for the single `may_assume` entry: `H_length_pastTypesL_le`, whose type is the
frozen statement of `length_pastTypesL_le` (`KEnumNodes.lean:45`) verbatim, specialised to the
node's `d` (`V` and its instances stay universally quantified, since the node quantifies `V` under
`∃ C`).  The alias `effKeysAtLM_time_le_proof` (same type) is the name requested by the workflow.

Source: the frozen docstring, "Time of one layer of keys, on the canonical dart and letter lists:
polynomial in `n·N^k·q^{km} + n + m + k` and the price `ce` (with `n ≥ |S|`)."

## Proof

Structural part (generic dart list `Ds` and letter list `Ls`, all helpers below):
* `mapL` of a `pure` body costs `|l| + 1` (`mapL_time`);
* `pastTypesLM a ≤ |Ds|(ce + |Ls| + 2) + 1` (`flatMapL_time_le`, `eqC_time`);
* `reportsLM T ≤ |T|(A + q^{|T|} + 2q + 2)` by induction on `T`, when every `pastTypesLM` costs
  `≤ A` and lists `≤ q` past types (`|reportsL T| ≤ q^{|T|}`);
* `listProdM Xs ≤ |Xs|(Y^{|Xs|} + 2Y + 1)` when every factor has length `≤ Y` (by induction; the
  partial products are `≤ Y^{|rest|+1}`; this is *not* bounded by the full product, which may be
  `0`);
* `outcomesLM ≤ k(k + N(Rm + 1) + 2) + 1 + k((NQ)^k + 2NQ + 1)` when the support lists have length
  `≤ N`, each listed tuple costs `≤ Rm` and has `≤ Q` reports; `|outcomesL| ≤ (NQ)^k`;
* `effKeysAtLM ≤ |Ds|(|Ls|(Out + B + 2) + 2) + 1` (`flatMapL_time_le` twice).

Instantiation (main theorem): `Ds = dartsQ P n` (`|Ds| ≤ |S|(d+2) ≤ n(d+2)`, `length_dartsQ_le`),
`Ls = lettersQ d` (`|Ls| = d!·d`, `length_lettersQ`), `q = qEff d` (`H_length_pastTypesL_le`),
`|T| ≤ m` for `T ∈ sE.L …` (`sE.mem_iff`, `hm`), `Q = q^m`, `(N q^m)^k = N^k q^{km}`.

Arithmetic part (`effKeysAtLM_time_le_arith`): with `X = n N^k q^{km} + n + m + k + 2`,
`K = 2q + d!·d + d + 4` and `Z = K·X ≥ 4`, every atom (`|Ds|`, `|Ls| + 2`, `2q + 2`, `k`, `m`,
`B = N^k q^{km} ≤ X` since `n ≥ |S| ≥ 1`) is `≤ Z`, and `kN, k·Nq^m, kB ≤ Z²` (for `k ≥ 1`,
`N ≤ Nq^m ≤ (Nq^m)^k`; the factor `k` kills the case `k = 0`, which is exactly the case of empty
reports); hence the time is `≤ (ce+1)·Z^8 ≤ (ce+1)·X^{8K+8}` (`K ≤ 2^K ≤ X^K`).  `C = 8K + 8`.

Status labels: **[PROVED]** sorry-free.
-/

namespace CritFPTAS.KEnum.N

open Finset

section Helpers

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val flatMapL_time flatMapL_time_le
  hc_sum_map_le_mul hc_mapL_time_le eqC eqC_val eqC_time)

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] (helper)** A `mapL` whose body is `pure` costs one step per cell plus one. -/
theorem effKeysAtLM_time_le_mapL_pure {α β : Type} (f : α → β) (l : List α) :
    (mapL (fun a => (pure (f a) : TimeM β)) l).time = l.length + 1 := by
  rw [mapL_time]
  simp

/-- **[PROVED] (helper)** Time of the past-type list of one vertex. -/
theorem effKeysAtLM_time_le_pastTypesLM (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (a : V) :
    (pastTypesLM ce Ls Ds a).time ≤ Ds.length * (ce + Ls.length + 2) + 1 := by
  simp only [pastTypesLM, time_bind, time_pure, add_zero]
  refine (flatMapL_time_le _ (c := ce + Ls.length + 1) (fun x => ?_) Ds).trans
    (le_of_eq (by ring))
  simp only [time_bind, eqC_time, eqC_val]
  by_cases h : x.2 = a
  · simp only [h, decide_true, if_true]
    rw [effKeysAtLM_time_le_mapL_pure]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false, time_pure]
    omega

/-- **[PROVED] (helper)** With at most `q` listed past types per vertex, a tuple `T` has at most
`q^{|T|}` listed reports. -/
theorem effKeysAtLM_time_le_reportsL (Ls : List (Letter d)) (Ds : List (Option V × V))
    {q : ℕ} (hq : ∀ a, (pastTypesL Ls Ds a).length ≤ q) :
    ∀ T : List V, (reportsL Ls Ds T).length ≤ q ^ T.length
  | [] => by simp [reportsL]
  | a :: T => by
    have ih := effKeysAtLM_time_le_reportsL Ls Ds hq T
    simp only [reportsL, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_cons, pow_succ]
    calc (pastTypesL Ls Ds a).length * (reportsL Ls Ds T).length ≤ q * q ^ T.length :=
          Nat.mul_le_mul (hq a) ih
      _ = q ^ T.length * q := Nat.mul_comm _ _

/-- **[PROVED] (helper)** Time of the reports of a tuple `T`. -/
theorem effKeysAtLM_time_le_reportsLM (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) {q A : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ a, (pastTypesL Ls Ds a).length ≤ q)
    (hA : ∀ a, (pastTypesLM ce Ls Ds a).time ≤ A) :
    ∀ T : List V, (reportsLM ce Ls Ds T).time ≤ T.length * (A + q ^ T.length + 2 * q + 2)
  | [] => by simp [reportsLM]
  | a :: T => by
    have ih := effKeysAtLM_time_le_reportsLM ce Ls Ds hq1 hq hA T
    have hR := effKeysAtLM_time_le_reportsL Ls Ds hq T
    have hfl : (flatMapL (fun h => mapL (fun r => (pure ((a, h) :: r) : TimeM (TrialReport V d)))
        (reportsL Ls Ds T)) (pastTypesL Ls Ds a)).time ≤ q * (q ^ T.length + 2) + 1 := by
      refine (flatMapL_time_le _ (c := q ^ T.length + 1) (fun h => ?_) _).trans ?_
      · rw [effKeysAtLM_time_le_mapL_pure]
        omega
      · have hqa := hq a
        calc (pastTypesL Ls Ds a).length * (q ^ T.length + 1 + 1) + 1
            ≤ q * (q ^ T.length + 1 + 1) + 1 := by gcongr
          _ = q * (q ^ T.length + 2) + 1 := by ring
    have hpow : T.length * q ^ T.length ≤ T.length * (q ^ T.length * q) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hq1)
    have hAa := hA a
    simp only [reportsLM, time_bind, reportsLM_val, pastTypesLM_val, List.length_cons, pow_succ]
    nlinarith

/-- **[PROVED] (helper)** A product of lists each of length `≤ Y` has at most `Y^{|Xs|}`
members. -/
theorem effKeysAtLM_time_le_listProd {α : Type} {Y : ℕ} :
    ∀ (Xs : List (List α)), (∀ xs ∈ Xs, xs.length ≤ Y) → (listProd Xs).length ≤ Y ^ Xs.length
  | [], _ => by simp [listProd]
  | xs :: rest, h => by
    have ih := effKeysAtLM_time_le_listProd rest
      (fun ys hys => h ys (List.mem_cons_of_mem _ hys))
    have hxs := h xs List.mem_cons_self
    simp only [listProd, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_cons, pow_succ]
    calc xs.length * (listProd rest).length ≤ Y * Y ^ rest.length := Nat.mul_le_mul hxs ih
      _ = Y ^ rest.length * Y := Nat.mul_comm _ _

/-- **[PROVED] (helper)** Time of the product of lists each of length `≤ Y`. -/
theorem effKeysAtLM_time_le_listProdM {α : Type} {Y : ℕ} :
    ∀ (Xs : List (List α)), (∀ xs ∈ Xs, xs.length ≤ Y) →
      (listProdM Xs).time ≤ Xs.length * (Y ^ Xs.length + 2 * Y + 1)
  | [], _ => by simp [listProdM]
  | xs :: rest, h => by
    have h' : ∀ ys ∈ rest, ys.length ≤ Y := fun ys hys => h ys (List.mem_cons_of_mem _ hys)
    have ih := effKeysAtLM_time_le_listProdM rest h'
    have hxs := h xs List.mem_cons_self
    have hlen := effKeysAtLM_time_le_listProd rest h'
    have hfl : (flatMapL (fun a => mapL (fun r => (pure (a :: r) : TimeM (List α)))
        (listProd rest)) xs).time ≤ Y ^ rest.length * Y + 2 * Y + 1 := by
      refine (flatMapL_time_le _ (c := (listProd rest).length + 1) (fun a => ?_) xs).trans ?_
      · rw [effKeysAtLM_time_le_mapL_pure]
      · calc xs.length * ((listProd rest).length + 1 + 1) + 1
            = xs.length * (listProd rest).length + 2 * xs.length + 1 := by ring
          _ ≤ Y * Y ^ rest.length + 2 * Y + 1 := by gcongr
          _ = Y ^ rest.length * Y + 2 * Y + 1 := by ring
    have hpow : rest.length * Y ^ rest.length ≤ rest.length * (Y ^ rest.length * Y) := by
      rcases Nat.eq_zero_or_pos Y with rfl | hY
      · rcases Nat.eq_zero_or_pos rest.length with h0 | h0
        · simp [h0]
        · rw [zero_pow (by omega)]
          simp
      · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hY)
    simp only [listProdM, time_bind, listProdM_val, List.length_cons, pow_succ]
    nlinarith

/-- **[PROVED] (helper)** The number of joint outcomes of one context. -/
theorem effKeysAtLM_time_le_outcomesL {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    {N Q : ℕ} (hN : ∀ i, (sE.L i j p c ℓ).length ≤ N)
    (hRl : ∀ i T, T ∈ sE.L i j p c ℓ → (reportsL Ls Ds T).length ≤ Q) :
    (outcomesL Ls Ds sE j p c ℓ).length ≤ (N * Q) ^ 𝔗.k := by
  unfold outcomesL
  refine (effKeysAtLM_time_le_listProd (Y := N * Q) _ ?_).trans (le_of_eq ?_)
  · intro xs hxs
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxs
    rw [List.length_flatMap]
    calc _ ≤ (sE.L i j p c ℓ).length * Q := hc_sum_map_le_mul _ _ (fun T hT => hRl i T hT)
      _ ≤ N * Q := Nat.mul_le_mul_right _ (hN i)
  · rw [List.length_map, List.length_finRange]

/-- **[PROVED] (helper)** Time of the joint outcomes of one context. -/
theorem effKeysAtLM_time_le_outcomesLM {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    {N Rm Q : ℕ} (hN : ∀ i, (sE.L i j p c ℓ).length ≤ N)
    (hR : ∀ i T, T ∈ sE.L i j p c ℓ → (reportsLM ce Ls Ds T).time ≤ Rm)
    (hRl : ∀ i T, T ∈ sE.L i j p c ℓ → (reportsL Ls Ds T).length ≤ Q) :
    (outcomesLM ce Ls Ds sE j p c ℓ).time ≤
      𝔗.k * (𝔗.k + N * (Rm + 1) + 2) + 1 + 𝔗.k * ((N * Q) ^ 𝔗.k + 2 * (N * Q) + 1) := by
  simp only [outcomesLM, time_bind]
  refine Nat.add_le_add ?_ ?_
  · refine (hc_mapL_time_le _ (c := 𝔗.k + N * (Rm + 1) + 1) (fun i => ?_) _).trans ?_
    · simp only [time_bind, readF, time_charge, val_charge]
      have hi := i.isLt
      have hfl : (flatMapL (reportsLM ce Ls Ds) (sE.L i j p c ℓ)).time ≤ N * (Rm + 1) + 1 := by
        rw [flatMapL_time]
        have h1 := hc_sum_map_le_mul (sE.L i j p c ℓ) (fun T => (reportsLM ce Ls Ds T).time)
          (fun T hT => hR i T hT)
        have h2 := hN i
        calc _ ≤ (sE.L i j p c ℓ).length * Rm + (sE.L i j p c ℓ).length + 1 := by omega
          _ = (sE.L i j p c ℓ).length * (Rm + 1) + 1 := by ring
          _ ≤ N * (Rm + 1) + 1 := by gcongr
      omega
    · rw [List.length_finRange]
  · refine (effKeysAtLM_time_le_listProdM (Y := N * Q) _ (fun xs hxs => ?_)).trans ?_
    · rw [mapL_val] at hxs
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxs
      simp only [val_bind, readF, val_charge, flatMapL_val, reportsLM_val]
      rw [List.length_flatMap]
      calc _ ≤ (sE.L i j p c ℓ).length * Q := hc_sum_map_le_mul _ _ (fun T hT => hRl i T hT)
        _ ≤ N * Q := Nat.mul_le_mul_right _ (hN i)
    · rw [mapL_val, List.length_map, List.length_finRange]

/-- **[PROVED] (helper)** Time of one layer of keys from per-context bounds. -/
theorem effKeysAtLM_time_le_layer {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : SuppEnum 𝔗) (j : ℕ) {Out B : ℕ}
    (hO : ∀ p c ℓ, (outcomesLM ce Ls Ds sE j p c ℓ).time ≤ Out)
    (hB : ∀ p c ℓ, (outcomesL Ls Ds sE j p c ℓ).length ≤ B) :
    (effKeysAtLM ce Ls Ds sE j).time ≤ Ds.length * (Ls.length * (Out + B + 2) + 2) + 1 := by
  unfold effKeysAtLM
  refine (flatMapL_time_le _ (c := Ls.length * (Out + B + 2) + 1) (fun x => ?_) Ds).trans
    (le_of_eq (by ring))
  refine (flatMapL_time_le _ (c := Out + B + 1) (fun ℓ => ?_) Ls).trans (le_of_eq (by ring))
  simp only [time_bind, outcomesLM_val]
  rw [effKeysAtLM_time_le_mapL_pure]
  have h1 := hO x.1 x.2 ℓ
  have h2 := hB x.1 x.2 ℓ
  omega

end Helpers

/-- **[PROVED] (helper) The arithmetic**: the structural bound of one layer is
`≤ (ce+1)·X^{8K+8}`, `X = n N^k Q^k + n + m + k + 2`, when `|Ls| + 2, 2q + 2 ≤ K`, `|Ds| ≤ K n`,
`n ≥ 1`, `Q ≥ 1`. -/
theorem effKeysAtLM_time_le_arith (K ce n k m N D L q Q : ℕ) (hL : L + 2 ≤ K)
    (hq : 2 * q + 2 ≤ K) (hD : D ≤ K * n) (hn : 1 ≤ n) (hQ : 1 ≤ Q) :
    D * (L * (k * (k + N * (m * (D * (ce + L + 2) + 1 + Q + 2 * q + 2) + 1) + 2) + 1 +
        k * ((N * Q) ^ k + 2 * (N * Q) + 1) + (N * Q) ^ k + 2) + 2) + 1 ≤
      (ce + 1) * (n * N ^ k * Q ^ k + n + m + k + 2) ^ (K * 8 + 8) := by
  obtain ⟨X, hX⟩ : ∃ X, X = n * N ^ k * Q ^ k + n + m + k + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (N * Q) ^ k := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ce + 1 := ⟨_, rfl⟩
  rw [← hX, ← hB, ← hU]
  have hBnX : n * B ≤ X := by
    have : n * B = n * N ^ k * Q ^ k := by rw [hB, mul_pow, Nat.mul_assoc]
    omega
  have hBX : B ≤ X := (Nat.le_mul_of_pos_left B hn).trans hBnX
  have hX2 : 2 ≤ X := by omega
  have hK2 : 2 ≤ K := by omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = K * X := ⟨_, rfl⟩
  have hXZ : X ≤ Z := hZ ▸ Nat.le_mul_of_pos_left X (by omega)
  have hKZ : K ≤ Z := hZ ▸ Nat.le_mul_of_pos_right K (by omega)
  have hZ4 : 4 ≤ Z := hZ ▸ Nat.mul_le_mul hK2 hX2
  have hDZ : D ≤ Z := hD.trans (hZ ▸ Nat.mul_le_mul_left K (by omega))
  have hLZ : L ≤ Z := by omega
  have hqZ : 2 * q + 2 ≤ Z := by omega
  have hkZ : k ≤ Z := by omega
  have hmZ : m ≤ Z := by omega
  have hBZ : B ≤ Z := by omega
  have hkB : k * B ≤ Z * Z := Nat.mul_le_mul hkZ hBZ
  have hYB : k * (N * Q) ≤ k * B := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Nat.mul_le_mul_left _ (hB ▸ Nat.le_self_pow (by omega) _)
  have hNB : k * N ≤ k * B :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right N hQ)).trans hYB
  have hkY : k * (N * Q) ≤ Z * Z := hYB.trans hkB
  have hkN : k * N ≤ Z * Z := hNB.trans hkB
  have hU1 : 1 ≤ U := by omega
  have hce : ce + L + 2 ≤ U * Z := by
    calc ce + L + 2 ≤ U * (L + 2) := by rw [hU]; nlinarith
      _ ≤ U * Z := Nat.mul_le_mul_left _ (by omega)
  have hpoly : Z * (Z * (Z * Z + (Z * Z) * Z * (Z * (U * Z) + 1 + Z) + Z * (Z * Z) + Z * Z +
      2 * Z + 1 + Z * Z + 2 * (Z * Z) + Z + Z + 2) + 2) + 1 ≤ U * Z ^ 8 := by
    have h1 : U * Z ^ 7 * 4 ≤ U * Z ^ 7 * Z := Nat.mul_le_mul_left _ hZ4
    have h2 : Z ^ 7 ≤ U * Z ^ 7 := Nat.le_mul_of_pos_left _ hU1
    have h3 : Z ^ 6 * 4 ≤ Z ^ 6 * Z := Nat.mul_le_mul_left _ hZ4
    have h4 : Z ^ 5 * 4 ≤ Z ^ 5 * Z := Nat.mul_le_mul_left _ hZ4
    have h5 : Z ^ 4 * 4 ≤ Z ^ 4 * Z := Nat.mul_le_mul_left _ hZ4
    have h6 : Z ^ 3 * 4 ≤ Z ^ 3 * Z := Nat.mul_le_mul_left _ hZ4
    have h7 : Z ^ 2 * 4 ≤ Z ^ 2 * Z := Nat.mul_le_mul_left _ hZ4
    have h8 : Z * 4 ≤ Z * Z := Nat.mul_le_mul_left _ hZ4
    nlinarith
  have hKX : K ≤ X ^ K := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX2 K)
  calc D * (L * (k * (k + N * (m * (D * (ce + L + 2) + 1 + Q + 2 * q + 2) + 1) + 2) + 1 +
        k * (B + 2 * (N * Q) + 1) + B + 2) + 2) + 1
      = D * (L * (k * k + (k * N) * m * (D * (ce + L + 2) + 1 + (2 * q + 2)) +
          m * (k * (N * Q)) + k * N + 2 * k + 1 + k * B + 2 * (k * (N * Q)) + k + B + 2) + 2) +
          1 := by ring
    _ ≤ Z * (Z * (Z * Z + (Z * Z) * Z * (Z * (U * Z) + 1 + Z) + Z * (Z * Z) + Z * Z + 2 * Z + 1 +
          Z * Z + 2 * (Z * Z) + Z + Z + 2) + 2) + 1 := by
        generalize k * N = a at hkN ⊢
        generalize k * (N * Q) = b at hkY ⊢
        generalize k * B = e at hkB ⊢
        gcongr
    _ ≤ U * Z ^ 8 := hpoly
    _ = U * (K ^ 8 * X ^ 8) := by rw [hZ, mul_pow]
    _ ≤ U * ((X ^ K) ^ 8 * X ^ 8) := by gcongr
    _ = U * X ^ (K * 8 + 8) := by rw [pow_add, pow_mul]

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED from `length_pastTypesL_le`] (v1, sub-node of `effKeysListM_time_le` and
`effKeysAtListM_time_le`) Time of one layer of keys**, on the canonical dart and letter lists:
polynomial in `n·N^k·q^{km} + n + m + k` and the price `ce` (with `n ≥ |S|`).
`C = 8K + 8` with `K = 2·qEff d + d!·d + d + 4`. -/
theorem effKeysAtLM_time_le (d : ℕ)
    (H_length_pastTypesL_le : ∀ {V : Type} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)
      (n : ℕ) (a : V), (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C := by
  refine ⟨(2 * qEff d + d.factorial * d + d + 4) * 8 + 8, ?_⟩
  intro V _ _ P ce n 𝔗 sE j N m hn hN hm
  have hq1 : 1 ≤ qEff d := by unfold qEff; omega
  have hqL : ∀ a, (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d :=
    fun a => H_length_pastTypesL_le P n a
  have hA : ∀ a, (pastTypesLM ce (lettersQ d) (dartsQ P n) a).time ≤
      (dartsQ P n).length * (ce + (lettersQ d).length + 2) + 1 :=
    fun a => effKeysAtLM_time_le_pastTypesLM ce _ _ a
  have hR : ∀ i p c ℓ T, T ∈ sE.L i j p c ℓ →
      (reportsLM ce (lettersQ d) (dartsQ P n) T).time ≤
        m * ((dartsQ P n).length * (ce + (lettersQ d).length + 2) + 1 + qEff d ^ m +
          2 * qEff d + 2) := by
    intro i p c ℓ T hT
    have hlen : T.length ≤ m := hm i j p c ℓ T ((sE.mem_iff _ _ _ _ _ _).1 hT)
    refine (effKeysAtLM_time_le_reportsLM ce _ _ hq1 hqL hA T).trans ?_
    have hpow : qEff d ^ T.length ≤ qEff d ^ m := Nat.pow_le_pow_right hq1 hlen
    gcongr
  have hRl : ∀ i p c ℓ T, T ∈ sE.L i j p c ℓ →
      (reportsL (lettersQ d) (dartsQ P n) T).length ≤ qEff d ^ m := by
    intro i p c ℓ T hT
    have hlen : T.length ≤ m := hm i j p c ℓ T ((sE.mem_iff _ _ _ _ _ _).1 hT)
    exact (effKeysAtLM_time_le_reportsL _ _ hqL T).trans (Nat.pow_le_pow_right hq1 hlen)
  have hlay := effKeysAtLM_time_le_layer ce (lettersQ d) (dartsQ P n) sE j
    (fun p c ℓ => effKeysAtLM_time_le_outcomesLM ce _ _ sE j p c ℓ (fun i => hN i j p c ℓ)
      (fun i T hT => hR i p c ℓ T hT) (fun i T hT => hRl i p c ℓ T hT))
    (fun p c ℓ => effKeysAtLM_time_le_outcomesL _ _ sE j p c ℓ (fun i => hN i j p c ℓ)
      (fun i T hT => hRl i p c ℓ T hT))
  refine hlay.trans ?_
  have hS : 0 < P.S.card := Finset.card_pos.2 ⟨P.root, P.root_mem⟩
  have hD : (dartsQ P n).length ≤ (2 * qEff d + d.factorial * d + d + 4) * n := by
    calc (dartsQ P n).length ≤ P.S.card * (d + 2) := length_dartsQ_le P n
      _ ≤ n * (2 * qEff d + d.factorial * d + d + 4) := Nat.mul_le_mul hn (by omega)
      _ = _ := Nat.mul_comm _ _
  rw [Nat.mul_comm 𝔗.k m, pow_mul (qEff d) m 𝔗.k]
  exact effKeysAtLM_time_le_arith _ ce n 𝔗.k m N (dartsQ P n).length (lettersQ d).length
    (qEff d) (qEff d ^ m) (by rw [length_lettersQ]; omega) (by omega) hD (by omega)
    (Nat.one_le_pow _ _ hq1)

/-- The same theorem under the name requested by the workflow task. -/
theorem effKeysAtLM_time_le_proof (d : ℕ)
    (H_length_pastTypesL_le : ∀ {V : Type} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)
      (n : ℕ) (a : V), (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C :=
  effKeysAtLM_time_le d H_length_pastTypesL_le

end Darts

end CritFPTAS.KEnum.N
