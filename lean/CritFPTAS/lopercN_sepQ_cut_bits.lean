import CritFPTAS.LOPercLemmas

/-!
# loperc node S2b `sepQ_cut_bits` (bits of the cut)

Frozen statement: `LOPercNodes.lean:410` (`CritFPTAS.LOPerc.sepQ_cut_bits`, v1, sha256
`d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §12.2, §13.  `may_assume`:
none.  The K-LA bit bound `ldlQ_bits` is the interface hypothesis `hK_ldlQ_bits` of the frozen
statement itself (verbatim).

Source: learner.md Lemma 8: "(ii) **Returns a direction** `x` with `x^T S x < 0`"; the witness bits
from the K-LA bound `ldlQ_bits`; "clearing denominators" (old `OnGrid`).

## Proof

Write `Z = size o + t + s + 2` (so `Z ≥ 2`) and bound every rational by a power of `Z` (`§1`, a
small calculus: a product of two numbers of size `≤ Z^k` has size `≤ Z^(k+1)`
(`sizeQ_mul_le`), a sum or difference `≤ Z^(k+3)` (`sizeQ_add_le`, `sizeQ_sub_le`), and a sum of
`n ≤ Z^a` numbers of size `≤ Z^k` has size `≤ Z^(a+k+3)` by **clearing denominators**
(`CriticalCounting.Walks.Cost.sizeQ_sumF_le`, bound `sumSz n S = 2nS + S + size n + 4`); never an
iterated `sizeQ_add_le` over a sum).  Then (`§3`):

* objective data: cores, `f`, `e` have size `≤ size o` (`LOT.sizeQ_core_le`, `LOT.sizeQ_f_le`,
  `LOT.sizeQ_e_le`),
  `r, m ≤ size o`, `N = m·r ≤ Z²`; so `vmat` entries and the point entries are `≤ Z`;
* the `ldlQ` inputs: `sym(H_j)` entries `≤ Z⁵`; `G_j` entries `≤ Z¹³` (`f fᵀ`, or the congruence
  `V_j H_j V_jᵀ` with two nested sums of `≤ Z²` terms); `S_{j,i}` entries `≤ Z¹⁹`, symmetrized
  `≤ Z²³`;
* the witnesses (`hK_ldlQ_bits` with `n = N` resp. `r` and `s = Z⁵` resp. `Z²³`; the `.neg x`
  branch of `AllQ` covers the witness, the `.psd` branch gives `negVec = 0`) have size
  `≤ (Z^25)^C₀ ≤ Z^K`, `K = 25·C₀ + 1`;
* the cut pieces `cutP ≤ Z^(K+1)`, `vtq ≤ Z^(K+5)`, `cutB ≤ Z^(K+9)`, `cutV ≤ Z^(K+6)`,
  `indV ∈ {0,1}`; the two sums `≤ Z^(K+5)` and `≤ Z^(K+17)`; the whole entry `≤ Z^(K+23)`.

Hence `C = 25·C₀ + 24` (`C₀` from `hK_ldlQ_bits`, chosen before every input).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost

/-! Helper lemmas of node S2b live in the sub-namespace `S2b` (no clash with other node files). -/

namespace S2b

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. A size calculus in powers of `Z` -/

theorem one_le_pow' {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) : 1 ≤ Z ^ k :=
  Nat.one_le_pow _ _ (by omega)

theorem sz_up {Z a b : ℕ} {x : ℚ} (hZ : 2 ≤ Z) (hx : sizeQ x ≤ Z ^ a) (h : a ≤ b) :
    sizeQ x ≤ Z ^ b :=
  hx.trans (Nat.pow_le_pow_right (by omega) h)

theorem nat_up {Z a b n : ℕ} (hZ : 2 ≤ Z) (hx : n ≤ Z ^ a) (h : a ≤ b) : n ≤ Z ^ b :=
  hx.trans (Nat.pow_le_pow_right (by omega) h)

theorem sz_zero {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) : sizeQ (0 : ℚ) ≤ Z ^ k := by
  rw [sizeQ_zero]; exact one_le_pow' hZ k

theorem sz_mul {Z k : ℕ} {x y : ℚ} (hZ : 2 ≤ Z) (hx : sizeQ x ≤ Z ^ k) (hy : sizeQ y ≤ Z ^ k) :
    sizeQ (x * y) ≤ Z ^ (k + 1) := by
  refine (sizeQ_mul_le x y).trans ?_
  rw [pow_succ]
  have : Z ^ k * 2 ≤ Z ^ k * Z := Nat.mul_le_mul_left _ hZ
  omega

theorem eight_mul_le {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) : 8 * Z ^ k ≤ Z ^ (k + 3) := by
  rw [pow_add]
  have h8 : 2 ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hZ 3
  have : Z ^ k * 2 ^ 3 ≤ Z ^ k * Z ^ 3 := Nat.mul_le_mul_left _ h8
  norm_num at this
  omega

theorem sz_add {Z k : ℕ} {x y : ℚ} (hZ : 2 ≤ Z) (hx : sizeQ x ≤ Z ^ k) (hy : sizeQ y ≤ Z ^ k) :
    sizeQ (x + y) ≤ Z ^ (k + 3) := by
  refine (sizeQ_add_le x y).trans ?_
  have h1 := one_le_pow' hZ k
  have h2 := eight_mul_le hZ k
  omega

theorem sz_sub {Z k : ℕ} {x y : ℚ} (hZ : 2 ≤ Z) (hx : sizeQ x ≤ Z ^ k) (hy : sizeQ y ≤ Z ^ k) :
    sizeQ (x - y) ≤ Z ^ (k + 3) := by
  refine (sizeQ_sub_le x y).trans ?_
  have h1 := one_le_pow' hZ k
  have h2 := eight_mul_le hZ k
  omega

theorem sz_ite {Z k : ℕ} {c : Prop} [Decidable c] {x y : ℚ} (hx : sizeQ x ≤ Z ^ k)
    (hy : sizeQ y ≤ Z ^ k) : sizeQ (if c then x else y) ≤ Z ^ k := by
  split_ifs <;> assumption

/-- **Clearing denominators**: a sum of `n ≤ Z^a` rationals of size `≤ Z^k`. -/
theorem sz_sum {Z a k n : ℕ} (hZ : 2 ≤ Z) (g : Fin n → ℚ) (hn : n ≤ Z ^ a)
    (hg : ∀ i, sizeQ (g i) ≤ Z ^ k) : sizeQ (∑ i, g i) ≤ Z ^ (a + k + 3) := by
  have h := CriticalCounting.Walks.Cost.sizeQ_sumF_le (fun i => (pure (g i) : TimeM ℚ))
    (S := Z ^ k) (Nb := Z ^ a) hg hn
  simp only [CriticalCounting.Walks.Cost.sumF_val] at h
  refine h.trans ?_
  unfold CriticalCounting.Walks.Cost.sumSz
  have hs : Nat.size (Z ^ a) ≤ Z ^ a := Nat.size_le.2 Nat.lt_two_pow_self
  have e1 : Z ^ a * Z ^ k = Z ^ (a + k) := (pow_add Z a k).symm
  have e2 : Z ^ a ≤ Z ^ (a + k) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right a k)
  have e3 : Z ^ k ≤ Z ^ (a + k) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left k a)
  have e4 := one_le_pow' hZ (a + k)
  have e5 := eight_mul_le hZ (a + k)
  omega

/-- `x / 2` multiplies the size bound by `Z` (`sizeQ 2⁻¹ ≤ sizeQ 2 = 3 ≤ Z²`). -/
theorem sz_half {Z k : ℕ} {x : ℚ} (hZ : 2 ≤ Z) (hk : 2 ≤ k) (hx : sizeQ x ≤ Z ^ k) :
    sizeQ (x / 2) ≤ Z ^ (k + 1) := by
  rw [div_eq_mul_inv]
  refine sz_mul hZ hx ?_
  have h3 : sizeQ (2⁻¹ : ℚ) ≤ 3 :=
    (sizeQ_inv_le 2).trans (by rw [show sizeQ (2 : ℚ) = 3 by decide])
  have : 2 ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hZ 2
  have := Nat.pow_le_pow_right (show 1 ≤ Z by omega) hk
  omega

/-- Three numbers below `Z^k` sum to at most `Z^(k+2)`. -/
theorem add3_le {Z k a b c : ℕ} (hZ : 2 ≤ Z) (ha : a ≤ Z ^ k) (hb : b ≤ Z ^ k)
    (hc : c ≤ Z ^ k) : a + b + c ≤ Z ^ (k + 2) := by
  rw [pow_add]
  have h4 : 2 ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hZ 2
  have : Z ^ k * 2 ^ 2 ≤ Z ^ k * Z ^ 2 := Nat.mul_le_mul_left _ h4
  norm_num at this
  omega

/-- The symmetrization of a matrix with entries `≤ Z^k` has entries `≤ Z^(k+4)`. -/
theorem sz_symQ {Z k n : ℕ} (hZ : 2 ≤ Z) (S : Matrix (Fin n) (Fin n) ℚ)
    (hS : ∀ a b, sizeQ (S a b) ≤ Z ^ k) (a b : Fin n) : sizeQ (symQ S a b) ≤ Z ^ (k + 4) :=
  sz_half hZ (by omega) (sz_add hZ (hS a b) (hS b a))

/-! ## 2. Sizes of the objective data and of the `ldlQ` witnesses -/

theorem r_le_size (o : ObjRepT V d) : o.r ≤ o.size := by unfold ObjRepT.size; omega

theorem len_le_size (o : ObjRepT V d) : o.ent.length ≤ o.size := by unfold ObjRepT.size; omega

theorem sizeQ_coreQ_le (o : ObjRepT V d) (j : ℕ) (i : Fin o.ent.length) (p q : Fin o.r) :
    sizeQ (coreQ o j i p q) ≤ o.size + 1 := by
  unfold coreQ
  split_ifs
  · exact (LOT.sizeQ_core_le o i p q).trans (Nat.le_succ _)
  · rw [sizeQ_zero]; omega

theorem sizeQ_vmat_le (o : ObjRepT V d) (j : ℕ) (p : Fin o.r) (a : Fin (nH o)) :
    sizeQ (vmat o j p a) ≤ o.size + 1 :=
  sizeQ_coreQ_le o j _ p _

/-- The negative direction of an `ldlQ` result obeys the `AllQ` bound (or is `0`). -/
theorem sizeQ_negVec_le {n : ℕ} (res : LDLRes n) {B : ℕ}
    (h : res.AllQ (fun q => sizeQ q ≤ B)) (hB : 1 ≤ B) (i : Fin n) :
    sizeQ (negVec res i) ≤ B := by
  cases res with
  | psd L D => simp only [negVec, sizeQ_zero]; exact hB
  | neg x => exact h i

theorem sizeQ_indV_le (o : ObjRepT V d) (t : ℕ) (θ' : ℚ) (H : Pt o t) :
    sizeQ (indV o t θ' H) ≤ 2 := by
  unfold indV
  split_ifs
  · rw [sizeQ_one]
  · rw [sizeQ_zero]; omega

/-! ## 3. The bound, step by step, at `Z = size o + t + s + 2` -/

section Steps

variable (o : ObjRepT V d) (t : ℕ) (H : Pt o t)

/-- `N = m·r ≤ Z²`. -/
theorem nH_le {Z : ℕ} (hO : o.size ≤ Z) : nH o ≤ Z ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul ((len_le_size o).trans hO) ((r_le_size o).trans hO)

/-- The congruence `V_j M V_jᵀ` of a matrix with entries `≤ Z` has entries `≤ Z¹³`. -/
theorem sz_congrV {Z : ℕ} (hZ : 2 ≤ Z) (hO : o.size + 1 ≤ Z) (j : ℕ)
    (M : Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (hM : ∀ a b, sizeQ (M a b) ≤ Z ^ 1)
    (p p' : Fin o.r) : sizeQ (congrV o j M p p') ≤ Z ^ 13 := by
  have hv : ∀ p a, sizeQ (vmat o j p a) ≤ Z ^ 1 := fun p a => by
    rw [pow_one]; exact (sizeQ_vmat_le o j p a).trans hO
  have hN := nH_le o (Z := Z) (by omega)
  unfold congrV
  refine sz_sum (a := 2) (k := 8) hZ _ hN fun a => ?_
  refine sz_mul hZ (sz_up hZ (hv p a) (by omega)) ?_
  exact sz_sum (a := 2) (k := 2) hZ _ hN fun b => sz_mul hZ (hM a b) (hv p' b)

/-- `G_j` entries `≤ Z¹³`. -/
theorem sz_gq {Z : ℕ} (hZ : 2 ≤ Z) (hO : o.size + 1 ≤ Z)
    (hH : ∀ j x y, sizeQ (H j x y) ≤ Z ^ 1) (k : ℕ) (p p' : Fin o.r) :
    sizeQ (gq o t H k p p') ≤ Z ^ 13 := by
  cases k with
  | zero =>
    have hf : ∀ p, sizeQ (o.f p) ≤ Z ^ 1 := fun p => by
      rw [pow_one]; exact (LOT.sizeQ_f_le o p).trans (by omega)
    exact sz_up hZ (sz_mul hZ (hf p) (hf p')) (by omega)
  | succ k =>
    simp only [gq]
    split_ifs with hk
    · exact sz_congrV o hZ hO k _ (hH _) p p'
    · exact sz_zero hZ 13

/-- `S_{j,i}` entries `≤ Z¹⁹`. -/
theorem sz_smat {Z : ℕ} (hZ : 2 ≤ Z) (hO : o.size + 1 ≤ Z) (ε : ℚ) (hε : sizeQ ε ≤ Z ^ 1)
    (hH : ∀ j x y, sizeQ (H j x y) ≤ Z ^ 1) (j : Fin t) (i : Fin o.ent.length)
    (q q' : Fin o.r) : sizeQ (smat o t ε H j i q q') ≤ Z ^ 19 := by
  unfold smat
  refine sz_sub (k := 16) hZ ?_ ?_
  · refine sz_add (k := 13) hZ (sz_gq o t H hZ hO hH _ q q') ?_
    exact sz_ite (sz_up hZ hε (by omega)) (sz_zero hZ 13)
  · unfold blk
    exact sz_up hZ (hH _ _ _) (by omega)

/-- **The `ldlQ` witness bound** at an exponent bound `k ≥ 1` of the input entries, `n ≤ Z^k`. -/
theorem sz_wit {Z k n C₀ : ℕ} (hZ : 2 ≤ Z) (hk : 1 ≤ k) (S : Matrix (Fin n) (Fin n) ℚ)
    (hC₀ : (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + Z ^ k + 2) ^ C₀))
    (hn : n ≤ Z ^ k) (i : Fin n) : sizeQ (negVec (ldlQ n S) i) ≤ Z ^ ((k + 2) * C₀) := by
  have h2 : 2 ≤ Z ^ k := hZ.trans (nat_up hZ (pow_one Z).ge hk)
  have hb : n + Z ^ k + 2 ≤ Z ^ (k + 2) := add3_le hZ hn le_rfl h2
  have hp : (n + Z ^ k + 2) ^ C₀ ≤ Z ^ ((k + 2) * C₀) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hb _
  exact (sizeQ_negVec_le _ hC₀ (Nat.one_le_pow _ _ (by omega)) i).trans hp

/-- `V_jᵀ y` entries `≤ Z^(K+5)` for `y ≤ Z^K`, `K ≥ 1`. -/
theorem sz_vtq {Z K : ℕ} (hZ : 2 ≤ Z) (hK : 1 ≤ K) (hO : o.size + 1 ≤ Z) (j : ℕ)
    (y : Fin o.r → ℚ) (hy : ∀ p, sizeQ (y p) ≤ Z ^ K) (a : Fin (nH o)) :
    sizeQ (vtq o j y a) ≤ Z ^ (K + 5) := by
  have hr : o.r ≤ Z ^ 1 := by rw [pow_one]; have := r_le_size o; omega
  have hv : ∀ p, sizeQ (vmat o j p a) ≤ Z ^ K := fun p =>
    sz_up hZ (by rw [pow_one]; exact (sizeQ_vmat_le o j p a).trans hO) hK
  unfold vtq
  exact sz_up hZ (sz_sum (a := 1) (k := K + 1) hZ _ hr fun p => sz_mul hZ (hv p) (hy p))
    (by omega)

/-- The cut of `H_j ⪰ 0`: entries `≤ Z^(K+1)`. -/
theorem sz_cutP {Z K : ℕ} (hZ : 2 ≤ Z) (j : Fin t) (y : Fin (nH o) → ℚ)
    (hy : ∀ p, sizeQ (y p) ≤ Z ^ K) (j' : Fin t) (a b : Fin (nH o)) :
    sizeQ (cutP o t j y j' a b) ≤ Z ^ (K + 1) := by
  unfold cutP outerQ
  exact sz_ite (sz_mul hZ (hy a) (hy b)) (sz_zero hZ _)

/-- The rank-one block: entries `≤ Z^(K+1)`. -/
theorem sz_blkOuter {Z K : ℕ} (hZ : 2 ≤ Z) (i : Fin o.ent.length) (y : Fin o.r → ℚ)
    (hy : ∀ p, sizeQ (y p) ≤ Z ^ K) (a b : Fin (nH o)) :
    sizeQ (blkOuter o i y a b) ≤ Z ^ (K + 1) := by
  unfold blkOuter
  exact sz_ite (sz_mul hZ (hy _) (hy _)) (sz_zero hZ _)

/-- The cut of `S_{j,i} ⪰ 0`: entries `≤ Z^(K+9)`. -/
theorem sz_cutB {Z K : ℕ} (hZ : 2 ≤ Z) (hK : 1 ≤ K) (hO : o.size + 1 ≤ Z) (j : Fin t)
    (i : Fin o.ent.length) (y : Fin o.r → ℚ) (hy : ∀ p, sizeQ (y p) ≤ Z ^ K) (j' : Fin t)
    (a b : Fin (nH o)) : sizeQ (cutB o t j i y j' a b) ≤ Z ^ (K + 9) := by
  unfold cutB
  refine sz_sub (k := K + 6) hZ ?_ ?_
  · refine sz_ite ?_ (sz_zero hZ _)
    unfold outerQ
    exact sz_mul hZ (sz_vtq o hZ hK hO _ y hy a) (sz_vtq o hZ hK hO _ y hy b)
  · exact sz_ite (sz_up hZ (sz_blkOuter o hZ i y hy a b) (by omega)) (sz_zero hZ _)

/-- The cut of the value constraint: entries `≤ Z^(K+6)`. -/
theorem sz_cutV {Z K : ℕ} (hZ : 2 ≤ Z) (hK : 1 ≤ K) (hO : o.size + 1 ≤ Z) (j' : Fin t)
    (a b : Fin (nH o)) : sizeQ (cutV o t j' a b) ≤ Z ^ (K + 6) := by
  have he : ∀ p, sizeQ (o.e p) ≤ Z ^ K := fun p =>
    sz_up hZ (by rw [pow_one]; exact (LOT.sizeQ_e_le o p).trans (by omega)) hK
  unfold cutV
  refine sz_ite ?_ (sz_zero hZ _)
  unfold outerQ
  exact sz_mul hZ (sz_vtq o hZ hK hO _ _ he a) (sz_vtq o hZ hK hO _ _ he b)

end Steps

end S2b

/-! ## 4. The node -/

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

open S2b in
/-- **(v1, sub-node of M2c) S2b. Bits of the cut** (learner.md Lemma 8: "(ii) **Returns a
direction** `x` with `x^T S x < 0`"; the witness bits from the K-LA bound `ldlQ_bits`, interface
hypothesis): the summed cut of `sepQ` has entries of size polynomial in the objective size, `t` and
the entry sizes of the point and the parameters (clearing denominators, old `OnGrid`).
Frozen statement `LOPercNodes.lean:410`, verbatim; `C = 25·C₀ + 24`. -/
theorem sepQ_cut_bits_proof
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H a : Pt o t)
      (s : ℕ), sizeQ ε ≤ s → sizeQ θ' ≤ s → (∀ j x y, sizeQ (H j x y) ≤ s) →
      sepQ o t ε θ' H = some a → ∀ j x y, sizeQ (a j x y) ≤ (o.size + t + s + 2) ^ C := by
  obtain ⟨C₀, hC₀⟩ := hK_ldlQ_bits
  refine ⟨25 * C₀ + 24, ?_⟩
  intro V _ o t ε θ' H a s hε _ hH hsep j x y
  have hZ : 2 ≤ o.size + t + s + 2 := by omega
  have hO : o.size + 1 ≤ o.size + t + s + 2 := by omega
  have hs : s ≤ o.size + t + s + 2 := by omega
  have ht : t ≤ (o.size + t + s + 2) ^ 1 := by rw [pow_one]; omega
  have hm : o.ent.length ≤ (o.size + t + s + 2) ^ 1 := by
    rw [pow_one]; have := len_le_size o; omega
  have hH1 : ∀ j x y, sizeQ (H j x y) ≤ (o.size + t + s + 2) ^ 1 := fun j x y => by
    rw [pow_one]; exact (hH j x y).trans hs
  have hε1 : sizeQ ε ≤ (o.size + t + s + 2) ^ 1 := by rw [pow_one]; exact hε.trans hs
  have hK : 1 ≤ 25 * C₀ + 1 := by omega
  -- the witnesses of `H_j ⪰ 0`: input entries `≤ Z⁵`, `N ≤ Z⁵`
  have hwP : ∀ j' (k : Fin (nH o)),
      sizeQ (negVec (resP o t H j') k) ≤ (o.size + t + s + 2) ^ (25 * C₀ + 1) := by
    intro j' k
    have hS : ∀ a b, sizeQ (symQ (H j') a b) ≤ (o.size + t + s + 2) ^ (1 + 4) :=
      sz_symQ hZ (H j') (hH1 j')
    have hN : nH o ≤ (o.size + t + s + 2) ^ (1 + 4) :=
      nat_up hZ (nH_le o (by omega)) (by omega)
    have := sz_wit hZ (by omega) (symQ (H j')) (hC₀ _ _ _ hS) hN k
    exact sz_up hZ this (by omega)
  -- the witnesses of `S_{j,i} ⪰ 0`: input entries `≤ Z²³`, `r ≤ Z²³`
  have hwB : ∀ j' i (k : Fin o.r),
      sizeQ (negVec (resB o t ε H j' i) k) ≤ (o.size + t + s + 2) ^ (25 * C₀ + 1) := by
    intro j' i k
    have hS : ∀ a b, sizeQ (symQ (smat o t ε H j' i) a b) ≤ (o.size + t + s + 2) ^ (19 + 4) :=
      sz_symQ hZ _ (sz_smat o t H hZ hO ε hε1 hH1 j' i)
    have hr : o.r ≤ (o.size + t + s + 2) ^ (19 + 4) :=
      nat_up hZ (by rw [pow_one]; have := r_le_size o; omega) (by omega)
    have := sz_wit hZ (by omega) (symQ (smat o t ε H j' i)) (hC₀ _ _ _ hS) hr k
    exact sz_up hZ this (by omega)
  -- the cut
  simp only [sepQ] at hsep
  split_ifs at hsep with hpos
  have ha := Option.some.inj hsep
  subst ha
  dsimp only
  have h1 : sizeQ (∑ j', cutP o t j' (negVec (resP o t H j')) j x y) ≤
      (o.size + t + s + 2) ^ (25 * C₀ + 1 + 17) :=
    sz_up hZ (sz_sum (a := 1) (k := 25 * C₀ + 1 + 1) hZ _ ht fun j' =>
      sz_cutP o t hZ j' _ (hwP j') j x y) (by omega)
  have h2 : sizeQ (∑ j', ∑ i, cutB o t j' i (negVec (resB o t ε H j' i)) j x y) ≤
      (o.size + t + s + 2) ^ (25 * C₀ + 1 + 17) :=
    sz_up hZ (sz_sum (a := 1) (k := 25 * C₀ + 1 + 13) hZ _ ht fun j' =>
      sz_up hZ (sz_sum (a := 1) (k := 25 * C₀ + 1 + 9) hZ _ hm fun i =>
        sz_cutB o t hZ hK hO j' i _ (hwB j' i) j x y) (by omega)) (by omega)
  have h3 : sizeQ (indV o t θ' H * cutV o t j x y) ≤ (o.size + t + s + 2) ^ (25 * C₀ + 1 + 20) :=
    sz_up hZ (sz_mul (k := 25 * C₀ + 1 + 6) hZ
      ((sizeQ_indV_le o t θ' H).trans
        ((show 2 ≤ (o.size + t + s + 2) ^ 1 by rw [pow_one]; exact hZ).trans
          (Nat.pow_le_pow_right (by omega) (by omega))))
      (sz_cutV o t hZ hK hO j x y)) (by omega)
  exact sz_up hZ (sz_add hZ (sz_add hZ h1 h2) h3) (by omega)

/-- The node under its frozen name (alias of `sepQ_cut_bits_proof`). -/
theorem sepQ_cut_bits
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H a : Pt o t)
      (s : ℕ), sizeQ ε ≤ s → sizeQ θ' ≤ s → (∀ j x y, sizeQ (H j x y) ≤ s) →
      sepQ o t ε θ' H = some a → ∀ j x y, sizeQ (a j x y) ≤ (o.size + t + s + 2) ^ C :=
  sepQ_cut_bits_proof hK_ldlQ_bits

end Node

end CritFPTAS.LOPerc.N
