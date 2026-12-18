import CriticalCounting.Walks.HardCore.AlgLevel

/-!
# Walks/HardCore/BridgeAffine: the residuals (3.8) are affine in the unknowns

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2–§3.3
(lane HC-bridge, deliverable 1(b), first step):

> Put `x = (q_1, …, q_d, p)`. For `1 ≤ i ≤ d + 1` take `u_{i,0} = b_{i−1}` and `u_{i,J} = 1_{i=d+1}`.
> With all `b_i` for `i > 0` and all intermediate `u_{i,j}` linear combinations of the current
> order-`l` cylinders, form for `0 ≤ j < J`
>   `E_{i,j} = u_{i,j} − x_i/(j+1) u_{i,j+1} − (b_i 1_{j even} if i ≤ d; 1_{j odd} if i = d+1)`. (3.8)
>
> The residuals are affine in these unknowns since the predictions are fixed.

## Results

* `uG`, `EG`, `coefG`, `constG`: the residual (3.8) over an arbitrary field, as a function of the
  values `L i j` of the unknown blocks, and HC-alg's coefficient/constant tables `coefB`, `constB`
  over an arbitrary field (`coefB_eq_coefG`, `constB_eq_constG`: definitionally the same over `ℚ`;
  `coefG_cast`: the cast to `ℝ`).
* **`EG_affine`**: for `j < J`, `E_{i,j} = constG_{i,j} + ∑_{i'} ∑_{j' < J} coefG_{i,j,i',j'} L_{i',j'}`.
  This checks HC-alg's tables `coefB`, `constB` (`AlgLevel.lean`) against the residual `EQ` they
  are meant to encode.
* `EQ_eq_EG` (HC-alg's span-form residual `EQ`) and `resE_eq_EG` (HC-fit's real residual `resE`)
  are instances of `EG` (definitional).
* `sum_wfun_fin`: `∑_w ν(w) f(w)` for a list sample is the sum over the list positions.

## Deviations

* Zero-based rows (as in the shared `Rows.lean`): row `i` is the paper's row `i + 1`; the paper's
  constant `u_{1,0} = b_0` is the block `(0, 0)`, which is not an unknown (`coefG` never refers to
  it).
* The sum over unknown blocks runs over `j' ∈ range J` (`j' : ℕ`), matching `coefB`'s `ℕ` argument.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset

section Generic

variable {K : Type*} [Field K] {d : ℕ}

/-- `u_{i,j}` of (3.8) given the values `L i j` of the unknown blocks (generic field). -/
def uG (J : ℕ) (b0 : K) (L : Fin (d + 1) → ℕ → K) (i : Fin (d + 1)) (j : ℕ) : K :=
  if j = 0 then (if (i : ℕ) = 0 then b0 else L i 0)
  else if j = J then (if i = Fin.last d then 1 else 0)
  else L i j

/-- The residual `E_{i,j}` of (3.8) given the values of the unknown blocks (generic field). -/
def EG (J : ℕ) (b0 : K) (x : Fin (d + 1) → K) (L : Fin (d + 1) → ℕ → K) (i : Fin (d + 1))
    (j : ℕ) : K :=
  uG J b0 L i j - x i / ((j : K) + 1) * uG J b0 L i (j + 1) -
    if (i : ℕ) < d then
      (if Even j then (if h : (i : ℕ) + 1 < d + 1 then uG J b0 L ⟨(i : ℕ) + 1, h⟩ 0 else 0)
        else 0)
    else (if Even j then 0 else 1)

/-- `coefB` over a generic field. -/
def coefG (J : ℕ) (x : Fin (d + 1) → K) (i : Fin (d + 1)) (j : ℕ) (i' : Fin (d + 1)) (j' : ℕ) :
    K :=
  (if i' = i ∧ j' = j ∧ ¬(j = 0 ∧ (i : ℕ) = 0) then 1 else 0)
  + (if i' = i ∧ j' = j + 1 ∧ j + 1 < J then -(x i / ((j : K) + 1)) else 0)
  + (if (i : ℕ) < d ∧ Even j ∧ (i' : ℕ) = (i : ℕ) + 1 ∧ j' = 0 then -1 else 0)

/-- `constB` over a generic field. -/
def constG (J : ℕ) (b0 : K) (x : Fin (d + 1) → K) (i : Fin (d + 1)) (j : ℕ) : K :=
  (if j = 0 ∧ (i : ℕ) = 0 then b0 else 0)
  + (if j + 1 = J ∧ i = Fin.last d then -(x i / ((j : K) + 1)) else 0)
  - (if (i : ℕ) < d then 0 else if Even j then 0 else 1)

lemma sum_ite_val_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (a : ℕ) (f : Fin n → M) :
    ∑ i : Fin n, (if (i : ℕ) = a then f i else 0) = if h : a < n then f ⟨a, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hba; exact hb (Fin.ext hba)
    · simp
  · exact sum_eq_zero fun i _ => by rw [if_neg]; omega

/-- **The residual is affine in the unknown blocks**: for `j < J`,
`E_{i,j} = constG + ∑_{i', j' < J} coefG_{i,j,i',j'} L_{i',j'}`. -/
theorem EG_affine {J : ℕ} (hJ : 0 < J) (b0 : K) (x : Fin (d + 1) → K)
    (L : Fin (d + 1) → ℕ → K) (i : Fin (d + 1)) {j : ℕ} (hj : j < J) :
    EG J b0 x L i j = constG J b0 x i j +
      ∑ i' : Fin (d + 1), ∑ j' ∈ range J, coefG J x i j i' j' * L i' j' := by
  have e1 : ∑ i' : Fin (d + 1), ∑ j' ∈ range J,
      (if i' = i ∧ j' = j ∧ ¬(j = 0 ∧ (i : ℕ) = 0) then (1 : K) else 0) * L i' j'
      = if ¬(j = 0 ∧ (i : ℕ) = 0) then L i j else 0 := by
    simp only [ite_mul, one_mul, zero_mul, ite_and]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    rw [Finset.sum_ite_eq']
    simp [hj]
  have e2 : ∑ i' : Fin (d + 1), ∑ j' ∈ range J,
      (if i' = i ∧ j' = j + 1 ∧ j + 1 < J then -(x i / ((j : K) + 1)) else 0) * L i' j'
      = if j + 1 < J then -(x i / ((j : K) + 1)) * L i (j + 1) else 0 := by
    simp only [ite_mul, zero_mul, ite_and]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    rw [Finset.sum_ite_eq']
    by_cases h1 : j + 1 < J <;> simp [h1]
  have e3 : ∑ i' : Fin (d + 1), ∑ j' ∈ range J,
      (if (i : ℕ) < d ∧ Even j ∧ (i' : ℕ) = (i : ℕ) + 1 ∧ j' = 0 then (-1 : K) else 0) * L i' j'
      = if (i : ℕ) < d ∧ Even j then
          (if h : (i : ℕ) + 1 < d + 1 then -L ⟨(i : ℕ) + 1, h⟩ 0 else 0) else 0 := by
    by_cases hc : (i : ℕ) < d ∧ Even j
    · rw [if_pos hc]
      have : ∀ i' : Fin (d + 1), ∑ j' ∈ range J,
          (if (i : ℕ) < d ∧ Even j ∧ (i' : ℕ) = (i : ℕ) + 1 ∧ j' = 0 then (-1 : K) else 0)
            * L i' j' = if (i' : ℕ) = (i : ℕ) + 1 then -L i' 0 else 0 := by
        intro i'
        by_cases hi' : (i' : ℕ) = (i : ℕ) + 1
        · rw [if_pos hi']
          simp only [hc.1, hc.2, hi', true_and, ite_mul, zero_mul, neg_one_mul]
          rw [Finset.sum_ite_eq']
          simp [hJ]
        · rw [if_neg hi']
          exact sum_eq_zero fun j' _ => by simp [hi']
      rw [sum_congr rfl fun i' _ => this i', sum_ite_val_eq]
    · rw [if_neg hc]
      refine sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => ?_
      rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), zero_mul]
  simp only [coefG, add_mul, sum_add_distrib]
  rw [e1, e2, e3]
  have hjJ : j ≠ J := by omega
  have hlast : (i : ℕ) < d ↔ i ≠ Fin.last d := by
    constructor
    · intro h h'; rw [h'] at h; simp at h
    · intro h; have := Fin.val_lt_last h; simpa using this
  have u1 : uG J b0 L i j = if j = 0 ∧ (i : ℕ) = 0 then b0 else L i j := by
    unfold uG
    by_cases hj0 : j = 0
    · subst hj0; by_cases hi0 : (i : ℕ) = 0 <;> simp [hi0]
    · simp [hj0, hjJ]
  have u2 : uG J b0 L i (j + 1) = if j + 1 = J then (if i = Fin.last d then 1 else 0)
      else L i (j + 1) := by
    unfold uG; simp
  have u3 : ∀ h : (i : ℕ) + 1 < d + 1, uG J b0 L ⟨(i : ℕ) + 1, h⟩ 0 = L ⟨(i : ℕ) + 1, h⟩ 0 := by
    intro h; unfold uG; simp
  unfold EG constG
  rw [u1, u2]
  simp only [u3]
  have hJ' : j + 1 < J ↔ ¬ j + 1 = J := by omega
  simp only [hJ']
  have pA : (if j = 0 ∧ (i : ℕ) = 0 then b0 else L i j)
      = (if j = 0 ∧ (i : ℕ) = 0 then b0 else 0) + (if ¬(j = 0 ∧ (i : ℕ) = 0) then L i j else 0) := by
    split_ifs <;> simp_all
  have pB : -(x i / ((j : K) + 1) * (if j + 1 = J then (if i = Fin.last d then 1 else 0)
        else L i (j + 1)))
      = (if j + 1 = J ∧ i = Fin.last d then -(x i / ((j : K) + 1)) else 0)
        + (if ¬ j + 1 = J then -(x i / ((j : K) + 1)) * L i (j + 1) else 0) := by
    by_cases p2 : j + 1 = J
    · by_cases pl : i = Fin.last d
      · rw [if_pos p2, if_pos pl, if_pos ⟨p2, pl⟩, if_neg (not_not.mpr p2)]; ring
      · rw [if_pos p2, if_neg pl, if_neg (fun h => pl h.2), if_neg (not_not.mpr p2)]; ring
    · rw [if_neg p2, if_neg (fun h => p2 h.1), if_pos p2]; ring
  have pC : -(if (i : ℕ) < d then
        (if Even j then (if h : (i : ℕ) + 1 < d + 1 then L ⟨(i : ℕ) + 1, h⟩ 0 else 0) else 0)
        else (if Even j then 0 else 1))
      = -(if (i : ℕ) < d then 0 else if Even j then (0 : K) else 1)
        + (if (i : ℕ) < d ∧ Even j then
          (if h : (i : ℕ) + 1 < d + 1 then -L ⟨(i : ℕ) + 1, h⟩ 0 else 0) else 0) := by
    by_cases p3 : (i : ℕ) < d
    · have hd' : (i : ℕ) + 1 < d + 1 := by omega
      by_cases p4 : Even j
      · have q : (i : ℕ) < d ∧ Even j := ⟨p3, p4⟩
        simp only [if_pos p3, if_pos p4, if_pos q, dif_pos hd']; ring
      · have q : ¬((i : ℕ) < d ∧ Even j) := fun h => p4 h.2
        simp only [if_pos p3, if_neg p4, if_neg q]; ring
    · have q : ¬((i : ℕ) < d ∧ Even j) := fun h => p3 h.1
      simp only [if_neg p3, if_neg q]; ring
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, pA]
  rw [show -(x i / ((j : K) + 1)) * (if j + 1 = J then (if i = Fin.last d then (1 : K) else 0)
        else L i (j + 1)) = -(x i / ((j : K) + 1) * (if j + 1 = J then
        (if i = Fin.last d then (1 : K) else 0) else L i (j + 1))) by ring, pB, pC]
  ring

end Generic

section Instances

lemma EQ_eq_EG {d N : ℕ} (J : ℕ) (b0 : ℚ) (Kl : Fin N → Fin N → ℚ)
    (x : Fin N → Fin (d + 1) → ℚ) (β : Fin (d + 1) → ℕ → Fin N → ℚ) (k : Fin N)
    (i : Fin (d + 1)) (j : ℕ) :
    EQ J b0 Kl x β k i j = EG J b0 (x k) (fun i j => ∑ k', β i j k' * Kl k k') i j := rfl

lemma coefB_eq_coefG {d : ℕ} (J : ℕ) (x : Fin (d + 1) → ℚ) (i : Fin (d + 1)) (j : ℕ)
    (i' : Fin (d + 1)) (j' : ℕ) : coefB J x i j i' j' = coefG J x i j i' j' := rfl

lemma constB_eq_constG {d : ℕ} (J : ℕ) (b0 : ℚ) (x : Fin (d + 1) → ℚ) (i : Fin (d + 1))
    (j : ℕ) : constB J b0 x i j = constG J b0 x i j := rfl

lemma coefG_cast {d : ℕ} (J : ℕ) (x : Fin (d + 1) → ℚ) (i : Fin (d + 1)) (j : ℕ)
    (i' : Fin (d + 1)) (j' : ℕ) :
    ((coefG J x i j i' j' : ℚ) : ℝ) = coefG J (fun i => (x i : ℝ)) i j i' j' := by
  unfold coefG
  push_cast
  split_ifs <;> simp

end Instances

section ResE

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- A sum against the weight function of a sample list is a sum over the list positions. -/
lemma sum_wfun_fin {t : ℕ} (out : List (Word d t × ℚ)) (f : Word d t → ℝ) :
    ∑ w, Sample.wfun out w * f w = ∑ k : Fin out.length, (out[k].2 : ℝ) * f out[k].1 := by
  rw [Sample.sum_wfun, ← Fin.sum_univ_fun_getElem]; rfl

lemma resE_eq_EG (J : ℕ) (b₀ : ℝ) {t : ℕ} (p : Word d t → ℝ) (pn : Word d (t + 1) → ℝ)
    (c : AuxCoef V d t) (i : Fin (d + 1)) (j : ℕ) (w : Word d t) :
    resE P st J b₀ p pn c i j w
      = EG J b₀ (fun i => xVec P st p pn i w) (fun i j => linCyl P st (c i j) w) i j := rfl

end ResE

end CriticalCounting.Walks.HardCore.Alg
