import CritFPTAS.klakitDefsLA
import CritFPTAS.LinOracleTBasic
import CriticalCounting.Walks.Cost.HCBrute

/-!
# klakit node `aggQ_grid` (v1 sub-node of `valQM_time_le`; `section Eval`)

Frozen statement: `KLANodes.lean:242` (`CritFPTAS.KLA.aggQ_grid`, v1); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (node 22).  `may_assume`: none.

Source: the v0 plan of `valQM_time_le`, report §4: "aggregates of layer `j` share the denominator
`D_f D_u (D_C D_A)^j` (clearing, old `OnGrid`/`sumL_time_grid`)".

## Statement (verbatim from the skeleton)

All aggregates `aggQ o A u j p k` of the layers `j ≤ t` lie on one grid `1/D` (old
`Walks.Cost.OnGrid`), with `D` and the magnitudes at most `2^{X^C}`, `X = o.size + t + w + s + 2`,
when the entries of the key matrices `A` and of the start vector `u` have `sizeQ ≤ s`.  Proved with
`C = 8`.

## Proof

Write `S = o.size`, `m = |o.ent|`, `r = o.r` and

* `D_f = ∏_p den(o.f p)`, `D_u = ∏_k den(u k)`, `D_C = ∏_{i,p,q} den((o.ent.get i).2 p q)`,
  `D_A = ∏_{i,p,q} den(A i p q)`;
* `Y = m + r + S + w + s`.

**Layer invariant** (`aggQ_grid_layer`, induction on `j`): `aggQ o A u j p k` lies on the grid
`D_f·D_u·(D_C·D_A)^j` with magnitude `2^{Y(j+1)}`.

* `j = 0`: `aggQ = f_p·u_k`; `f_p` on `D_f` with magnitude `2^S` (`LOT.sizeQ_f_le`), `u_k` on `D_u`
  with magnitude `2^s`; `OnGrid.mul`, and `S + s ≤ Y`.
* `j + 1`: `aggQ = Σ_i Σ_q coreQ_j(i)_{pq}·(A_i *ᵥ X_j[q])_k`.  The core entry is an entry of
  `o.ent` (grid `D_C`, magnitude `2^S` by `LOT.sizeQ_core_le`) or `0`; `(A_i *ᵥ X_j[q])_k =
  Σ_l A_i(k,l)·X_j[q][l]` lies on `D_A·D_j` with magnitude `w·2^s·2^{Y(j+1)}` (`OnGrid.mul` and the
  Finset-sum version `onGrid_finset_sum` of `OnGrid.list_sum`); the product on `D_C·D_A·D_j =
  D_{j+1}` with magnitude `2^S·w·2^s·2^{Y(j+1)}`; the double sum multiplies the magnitude by
  `m·r`, and `m·r·w ≤ 2^{m+r+w}` closes it at `2^{Y(j+2)}`.

**Assembly**: `D = D_t > 0`; a layer `j ≤ t` moves to `(D_t, 2^{Y(t+1)})` by `OnGrid.of_dvd`
(`pow_dvd_pow`) and `OnGrid.mono`.  Each denominator of a rational of size `≤ σ` is `< 2^σ`, so
(`Finset.prod_le_pow_card`) `D_t ≤ 2^{Sr + sw + (S r² m + s w² m) t} ≤ 2^{4X^5} ≤ 2^{X^8}`, and
`Y ≤ 2X` (`m + r ≤ S` by the definition of `ObjRepT.size`) gives `Y(t+1) ≤ 2X² ≤ X^8`.

Reused (exact names): `CriticalCounting.Walks.Cost.OnGrid`, `OnGrid.mul`, `OnGrid.add`,
`OnGrid.zero`, `OnGrid.mono`, `OnGrid.of_dvd` (`Walks/Cost/HCBase.lean`); `onGrid_finset_sum`
(`Walks/Cost/HCBrute.lean`); `onGrid_of_den_dvd`,
`natAbs_num_lt_two_pow`, `size_den_le` (`Walks/Cost/HCLevelBase.lean`); `CritFPTAS.LOT.sizeQ_f_le`,
`CritFPTAS.LOT.sizeQ_core_le` (`LinOracleTBasic.lean`); `CritFPTAS.KLA.aggQ`, `coreQ` (`KLADefs`);
Mathlib `Finset.prod_le_pow_card`, `Finset.dvd_prod_of_mem`, `Finset.prod_pos`, `Nat.size_le`, `Nat.lt_two_pow_self`, `pow_dvd_pow`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)
open CriticalCounting.Walks.Cost (OnGrid onGrid_of_den_dvd natAbs_num_lt_two_pow size_den_le
  onGrid_finset_sum)

/-! ## Helpers (prefixed `aggQ_grid_`) -/

/-- A rational of size `≤ σ` whose denominator divides `D` lies on the grid `D` with magnitude
`2^σ`. -/
theorem aggQ_grid_entry {q : ℚ} {D σ : ℕ} (hD : q.den ∣ D) (h : sizeQ q ≤ σ) :
    OnGrid D (2 ^ σ) q :=
  (onGrid_of_den_dvd hD).mono (natAbs_num_lt_two_pow h).le

/-- A rational of size `≤ σ` has denominator `< 2^σ`. -/
theorem aggQ_grid_den_le {q : ℚ} {σ : ℕ} (h : sizeQ q ≤ σ) : q.den ≤ 2 ^ σ :=
  (Nat.size_le.1 (size_den_le h)).le

/-- A product over `Fin n` of factors `≤ 2^a` is `≤ 2^{a n}`. -/
theorem aggQ_grid_prod_le {n a : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i ≤ 2 ^ a) :
    ∏ i, f i ≤ 2 ^ (a * n) := by
  have h1 := Finset.prod_le_pow_card (Finset.univ : Finset (Fin n)) f (2 ^ a) (fun i _ => h i)
  rw [Finset.card_univ, Fintype.card_fin, ← pow_mul] at h1
  exact h1

/-- A product of five numbers `≤ X` is `≤ X^5`. -/
theorem aggQ_grid_mul5 {X a b c e g : ℕ} (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) (he : e ≤ X)
    (hg : g ≤ X) : a * b * c * e * g ≤ X ^ 5 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he) hg
  calc a * b * c * e * g ≤ X * X * X * X * X := h
    _ = X ^ 5 := by ring

/-- The exponent arithmetic of the node: with `X = S + t + w + s + 2` and `m + r ≤ S`, the grid
exponent and every magnitude exponent `Y(j+1)`, `j ≤ t`, are `≤ X^8`. -/
theorem aggQ_grid_arith {X S r m s w t : ℕ} (hX : X = S + t + w + s + 2) (hmr : m + r ≤ S) :
    S * r + s * w + (S * r * r * m + s * w * w * m) * t ≤ X ^ 8 ∧
      ∀ j ≤ t, (m + r + S + w + s) * (j + 1) ≤ X ^ 8 := by
  have hX2 : 2 ≤ X := by omega
  have h1X : 1 ≤ X := by omega
  have hSX : S ≤ X := by omega
  have htX : t ≤ X := by omega
  have hwX : w ≤ X := by omega
  have hsX : s ≤ X := by omega
  have hmX : m ≤ X := by omega
  have hrX : r ≤ X := by omega
  have e5 : X ^ 5 ≤ X ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have e8 : 8 * X ^ 5 ≤ X ^ 8 := by
    have h3 : 2 ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hX2 3
    calc 8 * X ^ 5 ≤ X ^ 3 * X ^ 5 := Nat.mul_le_mul_right _ (by simpa using h3)
      _ = X ^ 8 := by ring
  refine ⟨?_, fun j hj => ?_⟩
  · have e1 : S * r * 1 * 1 * 1 ≤ X ^ 5 := aggQ_grid_mul5 hSX hrX h1X h1X h1X
    have e2 : s * w * 1 * 1 * 1 ≤ X ^ 5 := aggQ_grid_mul5 hsX hwX h1X h1X h1X
    have e3 : S * r * r * m * t ≤ X ^ 5 := aggQ_grid_mul5 hSX hrX hrX hmX htX
    have e4 : s * w * w * m * t ≤ X ^ 5 := aggQ_grid_mul5 hsX hwX hwX hmX htX
    simp only [mul_one] at e1 e2
    rw [Nat.add_mul]
    omega
  · have e1 : m + r + S + w + s ≤ X * X := by
      have : 2 * X ≤ X * X := Nat.mul_le_mul_right _ hX2
      omega
    have e2 : j + 1 ≤ X := by omega
    have e3 : (m + r + S + w + s) * (j + 1) ≤ X * X * X := Nat.mul_le_mul e1 e2
    have e4 : X * X * X * 1 * 1 ≤ X ^ 5 := aggQ_grid_mul5 le_rfl le_rfl le_rfl h1X h1X
    simp only [mul_one] at e4
    omega

/-- The product of the denominators of a vector of rationals of size `≤ σ`: every denominator
divides it, it is positive and `≤ 2^{σ n}`. -/
theorem aggQ_grid_den1 {n σ : ℕ} (x : Fin n → ℚ) (h : ∀ i, sizeQ (x i) ≤ σ) :
    (∀ i, (x i).den ∣ ∏ i, (x i).den) ∧ 0 < ∏ i, (x i).den ∧ ∏ i, (x i).den ≤ 2 ^ (σ * n) :=
  ⟨fun i => Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i),
    Finset.prod_pos fun i _ => (x i).den_pos,
    aggQ_grid_prod_le _ fun i => aggQ_grid_den_le (h i)⟩

/-- The product of the denominators of a family of `n × w × w'` rationals of size `≤ σ`. -/
theorem aggQ_grid_den3 {n w w' σ : ℕ} (x : Fin n → Fin w → Fin w' → ℚ)
    (h : ∀ i p q, sizeQ (x i p q) ≤ σ) :
    (∀ i p q, (x i p q).den ∣ ∏ i, ∏ p, ∏ q, (x i p q).den) ∧
      0 < ∏ i, ∏ p, ∏ q, (x i p q).den ∧
      ∏ i, ∏ p, ∏ q, (x i p q).den ≤ 2 ^ (σ * w' * w * n) :=
  ⟨fun i p q => ((Finset.dvd_prod_of_mem (fun q => (x i p q).den) (Finset.mem_univ q)).trans
      (Finset.dvd_prod_of_mem (fun p => ∏ q, (x i p q).den) (Finset.mem_univ p))).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ p, ∏ q, (x i p q).den) (Finset.mem_univ i)),
    Finset.prod_pos fun i _ => Finset.prod_pos fun p _ => Finset.prod_pos fun q _ =>
      (x i p q).den_pos,
    aggQ_grid_prod_le _ fun i => aggQ_grid_prod_le _ fun p => aggQ_grid_prod_le _ fun q =>
      aggQ_grid_den_le (h i p q)⟩

/-- The grid of layer `t` is `≤ 2^{S r + s w + (S r r m + s w w m) t}`. -/
theorem aggQ_grid_Dle {Df Du DC DA S r m s w : ℕ} (t : ℕ) (hDf : Df ≤ 2 ^ (S * r))
    (hDu : Du ≤ 2 ^ (s * w)) (hDC : DC ≤ 2 ^ (S * r * r * m)) (hDA : DA ≤ 2 ^ (s * w * w * m)) :
    Df * Du * (DC * DA) ^ t ≤ 2 ^ (S * r + s * w + (S * r * r * m + s * w * w * m) * t) :=
  calc Df * Du * (DC * DA) ^ t
      ≤ 2 ^ (S * r) * 2 ^ (s * w) * (2 ^ (S * r * r * m) * 2 ^ (s * w * w * m)) ^ t :=
        Nat.mul_le_mul (Nat.mul_le_mul hDf hDu) (Nat.pow_le_pow_left (Nat.mul_le_mul hDC hDA) t)
    _ = 2 ^ (S * r + s * w + (S * r * r * m + s * w * w * m) * t) := by
        rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add]

section Eval

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **Layer invariant**: the aggregates of layer `j` lie on the grid `D_f·D_u·(D_C·D_A)^j` with
magnitude `2^{Y(j+1)}`, `Y = |ent| + r + size o + w + s`, for any `D_f, D_u, D_C, D_A` that are
multiples of the respective denominators. -/
theorem aggQ_grid_layer (o : ObjRepT V d) {w s Df Du DC DA : ℕ}
    (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ)
    (hf : ∀ p, (o.f p).den ∣ Df) (hud : ∀ k, (u k).den ∣ Du)
    (hC : ∀ i p q, ((o.ent.get i).2 p q).den ∣ DC) (hAd : ∀ i p q, (A i p q).den ∣ DA)
    (hA : ∀ i p q, sizeQ (A i p q) ≤ s) (hu : ∀ k, sizeQ (u k) ≤ s) :
    ∀ j p k, OnGrid (Df * Du * (DC * DA) ^ j)
      (2 ^ ((o.ent.length + o.r + o.size + w + s) * (j + 1))) (aggQ o A u j p k)
  | 0, p, k => by
    simp only [aggQ, pow_zero, mul_one, zero_add]
    have h1 : OnGrid Df (2 ^ o.size) (o.f p) := aggQ_grid_entry (hf p) (LOT.sizeQ_f_le o p)
    have h2 : OnGrid Du (2 ^ s) (u k) := aggQ_grid_entry (hud k) (hu k)
    refine (h1.mul h2).mono ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  | j + 1, p, k => by
    have ih := aggQ_grid_layer o A u hf hud hC hAd hA hu j
    set Y := o.ent.length + o.r + o.size + w + s with hY
    set G := Df * Du * (DC * DA) ^ j with hG
    have hterm : ∀ i q, OnGrid (DC * (DA * G)) (2 ^ o.size * (w * (2 ^ s * 2 ^ (Y * (j + 1)))))
        (coreQ o j i p q * (A i *ᵥ aggQ o A u j q) k) := by
      intro i q
      have hc : OnGrid DC (2 ^ o.size) (coreQ o j i p q) := by
        simp only [coreQ]
        split_ifs
        · exact aggQ_grid_entry (hC i p q) (LOT.sizeQ_core_le o i p q)
        · exact OnGrid.zero.mono (Nat.zero_le _)
      have hv : OnGrid (DA * G) (w * (2 ^ s * 2 ^ (Y * (j + 1))))
          ((A i *ᵥ aggQ o A u j q) k) := by
        simp only [Matrix.mulVec, dotProduct]
        have := onGrid_finset_sum (Finset.univ : Finset (Fin w))
          (fun l => A i k l * aggQ o A u j q l)
          (fun l _ => (aggQ_grid_entry (hAd i k l) (hA i k l)).mul (ih q l))
        rwa [Finset.card_univ, Fintype.card_fin] at this
      exact hc.mul hv
    have hsum := onGrid_finset_sum (Finset.univ : Finset (Fin o.ent.length))
      (fun i => ∑ q, coreQ o j i p q * (A i *ᵥ aggQ o A u j q) k)
      (fun i _ => onGrid_finset_sum (Finset.univ : Finset (Fin o.r)) _ (fun q _ => hterm i q))
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    simp only [aggQ]
    have hdvd : DC * (DA * G) ∣ Df * Du * (DC * DA) ^ (j + 1) :=
      dvd_of_eq (by rw [hG, pow_succ]; ring)
    refine (hsum.of_dvd hdvd).mono ?_
    have hm : o.ent.length ≤ 2 ^ o.ent.length := Nat.lt_two_pow_self.le
    have hr : o.r ≤ 2 ^ o.r := Nat.lt_two_pow_self.le
    have hw : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
    calc o.ent.length * (o.r * (2 ^ o.size * (w * (2 ^ s * 2 ^ (Y * (j + 1))))))
        ≤ 2 ^ o.ent.length * (2 ^ o.r * (2 ^ o.size * (2 ^ w * (2 ^ s * 2 ^ (Y * (j + 1)))))) :=
          Nat.mul_le_mul hm (Nat.mul_le_mul hr (Nat.mul_le_mul_left _
            (Nat.mul_le_mul hw le_rfl)))
      _ = 2 ^ (Y * (j + 1 + 1)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          rw [hY]; ring

/-- **The node, with the explicit constant `C = 8`.** -/
theorem aggQ_grid_proof :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        ∀ j ≤ t, ∀ p k, CriticalCounting.Walks.Cost.OnGrid D
          (2 ^ ((o.size + t + w + s + 2) ^ C)) (aggQ o A u j p k) := by
  refine ⟨8, fun V _ o t w s A u hA hu => ?_⟩
  have hmr : o.ent.length + o.r ≤ o.size := by unfold ObjRepT.size; omega
  obtain ⟨hE1, hB⟩ := aggQ_grid_arith (X := o.size + t + w + s + 2) rfl hmr
  -- the four denominators
  obtain ⟨hf, hDf0, hDfle⟩ := aggQ_grid_den1 o.f (LOT.sizeQ_f_le o)
  obtain ⟨hud, hDu0, hDule⟩ := aggQ_grid_den1 u hu
  obtain ⟨hC, hDC0, hDCle⟩ := aggQ_grid_den3 (fun i p q => (o.ent.get i).2 p q)
    (LOT.sizeQ_core_le o)
  obtain ⟨hAd, hDA0, hDAle⟩ := aggQ_grid_den3 A hA
  have hL := aggQ_grid_layer o A u hf hud hC hAd hA hu
  refine ⟨(∏ p, (o.f p).den) * (∏ k, (u k).den) *
      ((∏ i, ∏ p, ∏ q, ((o.ent.get i).2 p q).den) * (∏ i, ∏ p, ∏ q, (A i p q).den)) ^ t,
    Nat.mul_pos (Nat.mul_pos hDf0 hDu0) (pow_pos (Nat.mul_pos hDC0 hDA0) t), ?_,
    fun j hj p k => ?_⟩
  · exact (aggQ_grid_Dle t hDfle hDule hDCle hDAle).trans (Nat.pow_le_pow_right two_pos hE1)
  · refine ((hL j p k).of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hj))).mono ?_
    exact Nat.pow_le_pow_right two_pos (hB j hj)

/-- The node under its skeleton name (node-file convention, report §12.5). -/
theorem aggQ_grid :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        ∀ j ≤ t, ∀ p k, CriticalCounting.Walks.Cost.OnGrid D
          (2 ^ ((o.size + t + w + s + 2) ^ C)) (aggQ o A u j p k) :=
  aggQ_grid_proof

end Eval

end CritFPTAS.KLA.N
