import CritFPTAS.LOPercLemmas

/-!
# loperc node M2c1 `sepQM_time_le` (time of one separation call)

Frozen statement: `LOPercNodes.lean:581` (`CritFPTAS.LOPerc.sepQM_time_le`, v1 sub-node of M2c;
skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the
frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §12.2, §13.  `may_assume`: M1d `sepQM_val`, taken below as
the explicit hypothesis `H_sepQM_val` whose type is verbatim the frozen statement
(`LOPercNodes.lean:509`), i.e. the type of the frozen constant (section variables
`{V : Type} [DecidableEq V] {d : ℕ}` made explicit as implicit binders), as in node M1f.
The K-LA bounds `ldlQ_bits`, `ldlQM_time_le` are the interface hypotheses `hK_ldlQ_bits`,
`hK_ldlQM_time_le` of the frozen statement itself (verbatim).

Source: learner.md §5.3 *Cost*: "each iteration runs `t + Σ m_j` exact LDLᵀ decompositions of size
`≤ N_j`"; `ldlQM` by the K-LA time bound and the witness bits by `ldlQ_bits`.

## Proof

Write `Z = size o + t + s + 2` (so `Z ≥ 2`).  Every rational that the mirror reads or computes has
size `≤ Z^B` (§1: the power-of-`Z` size calculus of node S2b, clearing denominators for sums), and
every primitive charge (a read, an `eqN`, a rational operation on operands of size `≤ Z^B`, one
`ldlQM`) is `≤ Z^T` (§2).  The combinators of §2 then bound a `tabM` of `n ≤ Z^a` cells of cost
`≤ Z^k` by `Z^(a+k+2)` (`tabP`), a `mapL` likewise (`mapP`), a `sumF` of `n ≤ Z^a` summands of
cost `≤ Z^k` and size `≤ Z^j` (`2a + 2j + 10 ≤ k`) by `Z^(a+k+1)` (`sumP`, `sumA`; from the old
`sumF_time_sz`), and a bind by one more power of `Z` than its two parts, with an invariant on the
intermediate value (`bnd`, `bnd0`, `bndA`).  The do-elaboration of `let x ← if c then … else …`
introduces join points (`have __do_jp := …`): inside a block they are removed by `simp`
(zeta) with `time_ite`, `val_ite` and `split_ifs`; in `sepQM` itself the indicator `iv` is handled
by `jpT`.  §3 bounds the pieces (`g0M`, `congrVM`, `gListM`, `symQM`, `sqM`, `valqM`, `vtqM`,
`cutEntM`); §4 chains the fourteen binds of `sepQM` and the six of its cut branch, with the
values supplied by `H_sepQM_val` (the stored `G_j`, `sqM`, `valqM`) and the proved leaf value
theorems (`symQM_val`, `ldlQM_val`, `negVecM_val`, `negIndM_val`, `vtqM_val`), and the witness
sizes by `hK_ldlQ_bits` (`.neg x` branch of `AllQ`; `negVec = 0` otherwise).

Sizes (exponents of `Z`): `H, ε, θ', f, e, V_j ≤ 1`; `sym(H_j) ≤ 5`; `G_j ≤ 13`;
`S_{j,i} ≤ 19`, `sym(S_{j,i}) ≤ 23`; `eᵀG_te ≤ 23`; witnesses `≤ K`; `V_jᵀy ≤ K + 5`; cut entry
partial values `≤ K + 20`.  Times: `gListM ≤ T + 24`, the two `ldlQ` tables `≤ T + 17`, `T + 22`,
`valqM ≤ T + 9`, `cutEntM ≤ T + 16`, the cut table `≤ T + 27`, the whole call `≤ T + 43`.

Constants (fixed before every input): `C₀` from `hK_ldlQ_bits`, `C₁` from `hK_ldlQM_time_le`,
`K = 25·C₀ + 1` (witness sizes `≤ Z^K`), `B = K + 25`, `T = 2B + 14 + 25·C₁`; the bound is
`Z^(T + 43)`, i.e. `C = 50·C₀ + 25·C₁ + 109`.

`cutEntM_time` runs with `maxHeartbeats 1000000` (eight `split_ifs` branches); before its
`omega` the charges are named by `generalize`, so that `omega` does not compare atoms such as
`sizeQ (a * b)` by unfolding.

Reused (exact names): `CriticalCounting.Walks.Cost.sumF_time_sz`, `sizeQ_sumF_le`, `sumSz`,
`sumF_val`, `mapL_time_le_mem` (old project, `Walks/Cost/HCLevelBase`, `HCBase`);
`CriticalCounting.Walks.Solve.tabM_time_le`, `tabM_val`, `readM_val`, `readV_val`;
`CriticalCounting.Ising.Cost.{sizeQ_mul_le, sizeQ_add_le, sizeQ_sub_le, sizeQ_inv_le, sizeQ_zero,
sizeQ_one, size_le_self, eqN_time}`, `TimeM.{time_bind, val_bind, time_pure, val_pure,
time_charge, val_charge}`; `CritFPTAS.KLA.{readM_time, readV_time, ldlQM_val, LDLRes.AllQ}`;
`CritFPTAS.LOT.{sizeQ_core_le, sizeQ_f_le, sizeQ_e_le}`; `CritFPTAS.LOPerc.{symQM_val, negVecM_val,
negIndM_val, vtqM_val}` (`LOPercLemmas`); the size calculus of node S2b
(`lopercN_sepQ_cut_bits.lean`, namespace `S2b`), copied into `M2c1` because node files do not
import each other.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM readM_val readV_val tabM_val tabM_time_le)
open CriticalCounting.Walks.Cost (sumF sumF_val sumSz sumF_time_sz sizeQ_sumF_le
  mapL_time_le_mem)

/-! Helper lemmas of node M2c1 live in the sub-namespace `M2c1` (no clash with other node files). -/

namespace M2c1

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. A size calculus in powers of `Z` (adapted from node S2b, `lopercN_sepQ_cut_bits.lean`) -/

theorem one_le_pow' {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) : 1 ≤ Z ^ k :=
  Nat.one_le_pow _ _ (by omega)

theorem sz_up {Z a b : ℕ} {x : ℚ} (hZ : 2 ≤ Z) (hx : sizeQ x ≤ Z ^ a) (h : a ≤ b) :
    sizeQ x ≤ Z ^ b :=
  hx.trans (Nat.pow_le_pow_right (by omega) h)

theorem nat_up {Z a b n : ℕ} (hZ : 2 ≤ Z) (hx : n ≤ Z ^ a) (h : a ≤ b) : n ≤ Z ^ b :=
  hx.trans (Nat.pow_le_pow_right (by omega) h)

theorem sz_zero {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) : sizeQ (0 : ℚ) ≤ Z ^ k := by
  rw [sizeQ_zero]; exact one_le_pow' hZ k

theorem sz_one {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) (hk : 1 ≤ k) : sizeQ (1 : ℚ) ≤ Z ^ k := by
  rw [sizeQ_one]; exact hZ.trans (nat_up hZ (pow_one Z).ge hk)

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
  have h := sizeQ_sumF_le (fun i => (pure (g i) : TimeM ℚ)) (S := Z ^ k) (Nb := Z ^ a) hg hn
  simp only [sumF_val] at h
  refine h.trans ?_
  unfold sumSz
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

theorem sizeQ_negInd_le {n : ℕ} (res : LDLRes n) : sizeQ (negInd res) ≤ 2 := by
  cases res with
  | psd L D => simp only [negInd, sizeQ_zero]; omega
  | neg x => simp only [negInd, sizeQ_one]; omega

/-- `N = m·r ≤ Z²`. -/
theorem nH_le (o : ObjRepT V d) {Z : ℕ} (hO : o.size ≤ Z) : nH o ≤ Z ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul ((len_le_size o).trans hO) ((r_le_size o).trans hO)

/-- The congruence `V_j M V_jᵀ` of a matrix with entries `≤ Z` has entries `≤ Z¹³`. -/
theorem sz_congrV (o : ObjRepT V d) {Z : ℕ} (hZ : 2 ≤ Z) (hO : o.size + 1 ≤ Z) (j : ℕ)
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
theorem sz_gq (o : ObjRepT V d) (t : ℕ) (H : Pt o t) {Z : ℕ} (hZ : 2 ≤ Z)
    (hO : o.size + 1 ≤ Z) (hH : ∀ j x y, sizeQ (H j x y) ≤ Z ^ 1) (k : ℕ) (p p' : Fin o.r) :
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
theorem sz_vtq (o : ObjRepT V d) {Z K : ℕ} (hZ : 2 ≤ Z) (hK : 1 ≤ K) (hO : o.size + 1 ≤ Z)
    (j : ℕ) (y : Fin o.r → ℚ) (hy : ∀ p, sizeQ (y p) ≤ Z ^ K) (a : Fin (nH o)) :
    sizeQ (vtq o j y a) ≤ Z ^ (K + 5) := by
  have hr : o.r ≤ Z ^ 1 := by rw [pow_one]; have := r_le_size o; omega
  have hv : ∀ p, sizeQ (vmat o j p a) ≤ Z ^ K := fun p =>
    sz_up hZ (by rw [pow_one]; exact (sizeQ_vmat_le o j p a).trans hO) hK
  unfold vtq
  exact sz_up hZ (sz_sum (a := 1) (k := K + 1) hZ _ hr fun p => sz_mul hZ (hv p) (hy p))
    (by omega)

/-! ## 2. A time calculus in powers of `Z` -/

theorem two_mul_le {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) : 2 * Z ^ k ≤ Z ^ (k + 1) := by
  rw [pow_succ]
  have := Nat.mul_le_mul_left (Z ^ k) hZ
  omega

/-- A bind, with an invariant `P` of the intermediate value. -/
theorem bnd {α β : Type} {Z a b c : ℕ} (hZ : 2 ≤ Z) {m : TimeM α} {f : α → TimeM β}
    (P : α → Prop) (hm : m.time ≤ Z ^ a) (hP : P m.val) (hf : ∀ x, P x → (f x).time ≤ Z ^ b)
    (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : (m >>= f).time ≤ Z ^ c := by
  rw [time_bind]
  have h1 := hf _ hP
  have h2 : Z ^ a ≤ Z ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : Z ^ b ≤ Z ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := two_mul_le hZ (c - 1)
  have h5 : c - 1 + 1 = c := by omega
  rw [h5] at h4
  omega

/-- A bind whose continuation is bounded at the computed value. -/
theorem bnd0 {α β : Type} {Z a b c : ℕ} (hZ : 2 ≤ Z) {m : TimeM α} {f : α → TimeM β}
    (hm : m.time ≤ Z ^ a) (hf : (f m.val).time ≤ Z ^ b) (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    (m >>= f).time ≤ Z ^ c :=
  bnd hZ (fun x => x = m.val) hm rfl (fun x hx => hx ▸ hf) ha hb

/-- A stored table of `n ≤ Z^a` cells of cost `≤ Z^k`. -/
theorem tabP {α : Type} {Z n a k c : ℕ} (hZ : 2 ≤ Z) (f : Fin n → TimeM α) (dflt : α)
    (hn : n ≤ Z ^ a) (h : ∀ i, (f i).time ≤ Z ^ k) (hc : a + k + 2 ≤ c) :
    (tabM n f dflt).time ≤ Z ^ c := by
  have h1 := tabM_time_le n f dflt (Z ^ k) h
  have h2 : n * Z ^ k ≤ Z ^ (a + k) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hn
  have h3 : n ≤ Z ^ (a + k) := nat_up hZ hn (by omega)
  have h4 := one_le_pow' hZ (a + k)
  have h5 := add3_le hZ h2 h3 h4
  have h6 : Z ^ (a + k + 2) ≤ Z ^ c := Nat.pow_le_pow_right (by omega) hc
  omega

/-- A `mapL` over a list of length `≤ Z^a`, cells of cost `≤ Z^k`. -/
theorem mapP {α β : Type} {Z a k c : ℕ} (hZ : 2 ≤ Z) (f : α → TimeM β) (l : List α)
    (hn : l.length ≤ Z ^ a) (h : ∀ x ∈ l, (f x).time ≤ Z ^ k) (hc : a + k + 2 ≤ c) :
    (mapL f l).time ≤ Z ^ c := by
  have h1 := mapL_time_le_mem f l h
  have h2 : l.length * Z ^ k ≤ Z ^ (a + k) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hn
  have h3 : l.length ≤ Z ^ (a + k) := nat_up hZ hn (by omega)
  have h4 := one_le_pow' hZ (a + k)
  have h5 := add3_le hZ h2 h3 h4
  have h6 : Z ^ (a + k + 2) ≤ Z ^ c := Nat.pow_le_pow_right (by omega) hc
  have h7 : l.length * (Z ^ k + 1) = l.length * Z ^ k + l.length := by ring
  omega

/-- A `sumF` of `n ≤ Z^a` summands of cost `≤ Z^k` and size `≤ Z^j` (`2a + 2j + 10 ≤ k`). -/
theorem sumP {Z n a k j c : ℕ} (hZ : 2 ≤ Z) (f : Fin n → TimeM ℚ) (hn : n ≤ Z ^ a)
    (hc : ∀ i, (f i).time ≤ Z ^ k) (hs : ∀ i, sizeQ (f i).val ≤ Z ^ j)
    (hjk : 2 * a + 2 * j + 10 ≤ k) (hcc : a + k + 1 ≤ c) : (sumF f).time ≤ Z ^ c := by
  have h := sumF_time_sz f (Nb := Z ^ a) (S := Z ^ j) (c := Z ^ k) hn hc hs
  have hss : sumSz (Z ^ a) (Z ^ j) ≤ Z ^ (a + j + 3) := by
    unfold sumSz
    have hs : Nat.size (Z ^ a) ≤ Z ^ a := Nat.size_le.2 Nat.lt_two_pow_self
    have e1 : Z ^ a * Z ^ j = Z ^ (a + j) := (pow_add Z a j).symm
    have e2 : Z ^ a ≤ Z ^ (a + j) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right a j)
    have e3 : Z ^ j ≤ Z ^ (a + j) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left j a)
    have e4 := one_le_pow' hZ (a + j)
    have e5 := eight_mul_le hZ (a + j)
    omega
  have h2 : 2 * sumSz (Z ^ a) (Z ^ j) + 1 ≤ Z ^ (a + j + 3 + 2) := by
    have := add3_le hZ hss hss (one_le_pow' hZ (a + j + 3))
    omega
  have h3 : (2 * sumSz (Z ^ a) (Z ^ j) + 1) ^ 2 ≤ Z ^ k := by
    calc _ ≤ (Z ^ (a + j + 3 + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = Z ^ (2 * a + 2 * j + 10) := by rw [← pow_mul]; congr 1; omega
      _ ≤ Z ^ k := Nat.pow_le_pow_right (by omega) hjk
  have h4 : Z ^ k + (2 * sumSz (Z ^ a) (Z ^ j) + 1) ^ 2 ≤ Z ^ (k + 1) := by
    have := two_mul_le hZ k; omega
  calc (sumF f).time ≤ Z ^ a * (Z ^ k + (2 * sumSz (Z ^ a) (Z ^ j) + 1) ^ 2) := h
    _ ≤ Z ^ a * Z ^ (k + 1) := Nat.mul_le_mul_left _ h4
    _ = Z ^ (a + k + 1) := by rw [← pow_add]; congr 1
    _ ≤ Z ^ c := Nat.pow_le_pow_right (by omega) hcc

/-- One rational operation on operands of size `≤ Z^a`, `Z^b` (`a, b ≤ B`, `2B + 4 ≤ T`). -/
theorem opT {Z B T a b : ℕ} (hZ : 2 ≤ Z) (hBT : 2 * B + 4 ≤ T) {x y : ℚ}
    (hx : sizeQ x ≤ Z ^ a) (ha : a ≤ B) (hy : sizeQ y ≤ Z ^ b) (hb : b ≤ B) :
    (sizeQ x + sizeQ y + 1) ^ 2 ≤ Z ^ T := by
  have h1 := add3_le hZ (sz_up hZ hx ha) (sz_up hZ hy hb) (one_le_pow' hZ B)
  calc _ ≤ (Z ^ (B + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = Z ^ (2 * B + 4) := by rw [← pow_mul]; congr 1; omega
    _ ≤ Z ^ T := Nat.pow_le_pow_right (by omega) hBT

/-- An index read: `i + 1 ≤ n ≤ Z^a`. -/
theorem rdV {α : Type} {Z n a T : ℕ} (hZ : 2 ≤ Z) (v : Fin n → α) (i : Fin n)
    (hn : n ≤ Z ^ a) (haT : a ≤ T) : (readV v i).time ≤ Z ^ T := by
  rw [readV_time]
  have := i.isLt
  exact nat_up hZ (by omega) haT

/-- A matrix read: `i + j + 2 ≤ n + m ≤ Z^(a+1)`. -/
theorem rdM {Z n m a T : ℕ} (hZ : 2 ≤ Z) (A : Matrix (Fin n) (Fin m) ℚ) (i : Fin n) (j : Fin m)
    (hn : n ≤ Z ^ a) (hm : m ≤ Z ^ a) (haT : a + 1 ≤ T) : (readM A i j).time ≤ Z ^ T := by
  rw [readM_time]
  have := i.isLt
  have := j.isLt
  have := two_mul_le hZ a
  exact nat_up hZ (by omega) haT

/-- An `eqN` on numbers `≤ Z^a`. -/
theorem eqT {Z a T : ℕ} (hZ : 2 ≤ Z) {x y : ℕ} (hx : x ≤ Z ^ a) (hy : y ≤ Z ^ a)
    (haT : a + 2 ≤ T) : (eqN x y).time ≤ Z ^ T := by
  rw [eqN_time]
  have h1 := (size_le_self x).trans hx
  have h2 := (size_le_self y).trans hy
  exact nat_up hZ (add3_le hZ h1 h2 (one_le_pow' hZ a)) haT

/-- `if` on a Boolean: the larger branch. -/
theorem iteT {α : Type} {Z k : ℕ} (b : Bool) {A B : TimeM α} (hA : A.time ≤ Z ^ k)
    (hB : B.time ≤ Z ^ k) : (if b then A else B).time ≤ Z ^ k := by
  cases b
  · simpa using hB
  · simpa using hA

theorem negVecM_time {n : ℕ} (res : LDLRes n) : (negVecM res).time ≤ n + 1 := by
  cases res with
  | psd L D =>
    have := tabM_time_le n (fun _ => (pure 0 : TimeM ℚ)) 0 0 (fun _ => by simp)
    simp only [negVecM, zeroVecM]
    omega
  | neg x => simp [negVecM]

theorem negIndM_time {n : ℕ} (res : LDLRes n) : (negIndM res).time = 0 := by
  cases res <;> rfl


theorem pow_mono' {Z a b : ℕ} (hZ : 2 ≤ Z) (h : a ≤ b) : Z ^ a ≤ Z ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem sz_two {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) (hk : 2 ≤ k) : sizeQ (2 : ℚ) ≤ Z ^ k := by
  rw [show sizeQ (2 : ℚ) = 3 by decide]
  have : 2 ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hZ 2
  have := pow_mono' hZ hk (Z := Z)
  omega

/-- One `ldlQM` call (interface hypothesis `hK_ldlQM_time_le`, constant `C₁`). -/
theorem ldlT {Z k n C₁ : ℕ} (hZ : 2 ≤ Z) (hk : 1 ≤ k)
    (hL : ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQM n S).time ≤ (n + s + 2) ^ C₁)
    (S : Matrix (Fin n) (Fin n) ℚ) (hS : ∀ a b, sizeQ (S a b) ≤ Z ^ k) (hn : n ≤ Z ^ k) :
    (ldlQM n S).time ≤ Z ^ ((k + 2) * C₁) := by
  have h2 : 2 ≤ Z ^ k := hZ.trans (nat_up hZ (pow_one Z).ge hk)
  have hb : n + Z ^ k + 2 ≤ Z ^ (k + 2) := add3_le hZ hn le_rfl h2
  refine (hL n _ S hS).trans ?_
  rw [pow_mul]; exact Nat.pow_le_pow_left hb _

theorem getLT {α : Type} {Z a T : ℕ} (hZ : 2 ≤ Z) (l : List α) (i : ℕ) (dflt : α)
    (hi : i + 1 ≤ Z ^ a) (haT : a ≤ T) : (getL l i dflt).time ≤ Z ^ T :=
  nat_up hZ hi haT

/-- `.time` and `.val` through an `if`. -/
theorem time_ite {α : Type} (c : Prop) [Decidable c] (A B : TimeM α) :
    (if c then A else B).time = if c then A.time else B.time := by
  split_ifs <;> rfl

theorem val_ite {α : Type} (c : Prop) [Decidable c] (A B : TimeM α) :
    (if c then A else B).val = if c then A.val else B.val := by
  split_ifs <;> rfl

theorem getL_val' {α : Type} (l : List α) (i : ℕ) (dflt : α) : (getL l i dflt).val = l.getD i dflt :=
  rfl

/-- The join point of `let x ← if c then pure a else pure b; K x` (the do-elaboration). -/
theorem jpT {α β : Type} {Z k : ℕ} (c : Bool) (a b : α) (K : α → TimeM β) (P : α → Prop)
    (ha : P a) (hb : P b) (hK : ∀ x, P x → (K x).time ≤ Z ^ k) :
    (if c then (pure a >>= K) else (pure b >>= K)).time ≤ Z ^ k := by
  cases c
  · simpa [time_bind] using hK b hb
  · simpa [time_bind] using hK a ha

theorem sixteen_mul_le {Z : ℕ} (hZ : 2 ≤ Z) (k : ℕ) : 16 * Z ^ k ≤ Z ^ (k + 4) := by
  rw [pow_add]
  have h8 : 2 ^ 4 ≤ Z ^ 4 := Nat.pow_le_pow_left hZ 4
  have : Z ^ k * 2 ^ 4 ≤ Z ^ k * Z ^ 4 := Nat.mul_le_mul_left _ h8
  norm_num at this
  omega

/-- A bind whose first part comes with its invariant. -/
theorem bndA {α β : Type} {Z a b c : ℕ} (hZ : 2 ≤ Z) {m : TimeM α} {f : α → TimeM β}
    (P : α → Prop) (hm : m.time ≤ Z ^ a ∧ P m.val) (hf : ∀ x, P x → (f x).time ≤ Z ^ b)
    (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : (m >>= f).time ≤ Z ^ c :=
  bnd hZ P hm.1 hm.2 hf ha hb

/-- A `sumF`: time and size together (clearing denominators for the size). -/
theorem sumA {Z n a k j c e : ℕ} (hZ : 2 ≤ Z) (f : Fin n → TimeM ℚ) (hn : n ≤ Z ^ a)
    (h : ∀ i, (f i).time ≤ Z ^ k ∧ sizeQ (f i).val ≤ Z ^ j)
    (hjk : 2 * a + 2 * j + 10 ≤ k) (hcc : a + k + 1 ≤ c) (he : a + j + 3 ≤ e) :
    (sumF f).time ≤ Z ^ c ∧ sizeQ (sumF f).val ≤ Z ^ e :=
  ⟨sumP hZ f hn (fun i => (h i).1) (fun i => (h i).2) hjk hcc,
   by rw [sumF_val]; exact sz_up hZ (sz_sum hZ (fun i => (f i).val) hn (fun i => (h i).2)) he⟩

/-! ## 3. The pieces -/

section Pieces

variable (o : ObjRepT V d) {Z B T : ℕ} (hZ : 2 ≤ Z) (hO : o.size + 1 ≤ Z) (hB : 25 ≤ B)
  (hBT : 2 * B + 14 ≤ T)

include hZ hO in
theorem r_le : o.r ≤ Z ^ 1 := by
  rw [pow_one]; have := r_le_size o; omega

include hZ hO in
theorem m_le : o.ent.length ≤ Z ^ 1 := by
  rw [pow_one]; have := len_le_size o; omega

include hZ hO in
theorem N_le : nH o ≤ Z ^ 2 := nH_le o (by omega)

include hZ hO in
theorem f_le (p : Fin o.r) : sizeQ (o.f p) ≤ Z ^ 1 := by
  rw [pow_one]; exact (LOT.sizeQ_f_le o p).trans (by omega)

include hZ hO in
theorem e_le (p : Fin o.r) : sizeQ (o.e p) ≤ Z ^ 1 := by
  rw [pow_one]; exact (LOT.sizeQ_e_le o p).trans (by omega)

include hZ hO in
theorem v_le (j : ℕ) (p : Fin o.r) (a : Fin (nH o)) : sizeQ (vmat o j p a) ≤ Z ^ 1 := by
  rw [pow_one]; exact (sizeQ_vmat_le o j p a).trans hO

include hZ hO hB hBT in
/-- `G_0 = f fᵀ`, stored. -/
theorem g0M_time : (g0M o).time ≤ Z ^ (T + 8) := by
  have hr := r_le o hZ hO
  have hf := f_le o hZ hO
  unfold g0M
  refine tabP hZ _ _ hr (k := T + 5) (fun p => ?_) (by omega)
  refine tabP hZ _ _ hr (k := T + 2) (fun p' => ?_) (by omega)
  simp only [time_bind, readV_val]
  have h1 := rdV hZ o.f p hr (T := T) (by omega)
  have h2 := rdV hZ o.f p' hr (T := T) (by omega)
  have h3 : (mulQ (o.f p) (o.f p')).time ≤ Z ^ T :=
    opT hZ (B := B) (by omega) (hf p) (by omega) (hf p') (by omega)
  have := add3_le hZ h1 h2 h3
  omega

include hZ hO hB hBT in
/-- `V_j M V_jᵀ` for `M` with entries `≤ Z`. -/
theorem congrVM_time (j : ℕ) (M : Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (hM : ∀ a b, sizeQ (M a b) ≤ Z ^ 1) : (congrVM (vmat o j) M).time ≤ Z ^ (T + 17) := by
  have hr := r_le o hZ hO
  have hr2 : o.r ≤ Z ^ 2 := nat_up hZ hr (by norm_num)
  have hN := N_le o hZ hO
  have hv := v_le o hZ hO j
  have hin : ∀ (p' : Fin o.r) (a : Fin (nH o)), sizeQ (∑ b, M a b * vmat o j p' b) ≤ Z ^ 7 :=
    fun p' a => sz_sum (a := 2) (k := 2) hZ _ hN fun b => sz_mul hZ (hM a b) (hv p' b)
  unfold congrVM
  refine tabP hZ _ _ hr (k := T + 14) (fun p => ?_) (by omega)
  refine tabP hZ _ _ hr (k := T + 11) (fun p' => ?_) (by omega)
  refine sumP hZ _ hN (k := T + 8) (j := 8) (fun a => ?_) (fun a => ?_) (by omega) (by omega)
  · refine bnd0 hZ (a := T) (b := T + 7) (rdM hZ _ p a hr2 hN (by omega)) ?_ (by omega)
      (by omega)
    refine bnd hZ (fun s => sizeQ s ≤ Z ^ 7) (a := T + 6) (b := T) ?_ ?_ (fun s hs => ?_)
      (by omega) (by omega)
    · refine sumP hZ _ hN (k := T + 3) (j := 2) (fun b => ?_) (fun b => ?_) (by omega)
        (by omega)
      · simp only [time_bind, readM_val]
        have h1 := rdM hZ M a b hN hN (T := T) (by omega)
        have h2 := rdM hZ (vmat o j) p' b hr2 hN (T := T) (by omega)
        have h3 : (mulQ (M a b) (vmat o j p' b)).time ≤ Z ^ T :=
          opT hZ (B := B) (by omega) (hM a b) (by omega) (hv p' b) (by omega)
        have := add3_le hZ h1 h2 h3
        have := pow_mono' hZ (show T + 2 ≤ T + 3 by omega) (Z := Z)
        omega
      · simp only [val_bind, readM_val, mulQ, val_charge]
        exact sz_mul hZ (hM a b) (hv p' b)
    · simp only [sumF_val, val_bind, readM_val, mulQ, val_charge]
      exact hin p' a
    · exact opT hZ (B := B) (by omega) (hv p a) (by omega) hs (by omega)
  · simp only [sumF_val, val_bind, readM_val, mulQ, val_charge]
    exact sz_mul hZ (sz_up hZ (hv p a) (by omega)) (hin p' a)

include hZ hO hB hBT in
/-- The stored list `[G_0, …, G_t]`. -/
theorem gListM_time (t : ℕ) (H : Pt o t) (ht : t ≤ Z) (hH : ∀ j x y, sizeQ (H j x y) ≤ Z ^ 1) :
    (gListM o t (fun j => vmat o j) H).time ≤ Z ^ (T + 24) := by
  have ht1 : t ≤ Z ^ 1 := by rw [pow_one]; exact ht
  unfold gListM
  refine bnd0 hZ (a := T + 8) (b := T + 23) (g0M_time o hZ hO hB hBT) ?_ (by omega) (by omega)
  refine bnd0 hZ (a := T + 22) (b := 0) ?_ ?_ (by omega) (by omega)
  · refine mapP hZ _ _ (a := 1) (k := T + 19) (by rw [List.length_finRange]; exact ht1)
      (fun j _ => ?_) (by omega)
    refine bnd0 hZ (a := T) (b := T + 18) (rdV hZ _ j ht1 (by omega)) ?_ (by omega) (by omega)
    refine bnd0 hZ (a := T) (b := T + 17) (rdV hZ _ j ht1 (by omega)) ?_ (by omega) (by omega)
    exact congrVM_time o hZ hO hB hBT j (H j) (hH j)
  · exact Nat.zero_le _

include hZ hB hBT in
/-- Symmetrization of an `n × n` matrix, `n ≤ Z²`, entries `≤ Z^k`, `k + 3 ≤ B`. -/
theorem symQM_time {n k : ℕ} (hn : n ≤ Z ^ 2) (S : Matrix (Fin n) (Fin n) ℚ)
    (hS : ∀ a b, sizeQ (S a b) ≤ Z ^ k) (hk : k + 3 ≤ B) : (symQM S).time ≤ Z ^ (T + 12) := by
  unfold symQM
  refine tabP hZ _ _ hn (k := T + 8) (fun a => ?_) (by omega)
  refine tabP hZ _ _ hn (k := T + 4) (fun b => ?_) (by omega)
  simp only [time_bind, readM_val, addQ, divQ, time_charge, val_charge]
  have h1 := rdM hZ S a b hn hn (T := T) (by omega)
  have h2 := rdM hZ S b a hn hn (T := T) (by omega)
  have h3 : (sizeQ (S a b) + sizeQ (S b a) + 1) ^ 2 ≤ Z ^ T :=
    opT hZ (B := B) (by omega) (hS a b) (by omega) (hS b a) (by omega)
  have h4 : (sizeQ (S a b + S b a) + sizeQ (2 : ℚ) + 1) ^ 2 ≤ Z ^ T :=
    opT hZ (B := B) (by omega) (sz_add hZ (hS a b) (hS b a)) hk (sz_two hZ 2 le_rfl) (by omega)
  have e8 := eight_mul_le hZ T
  have := pow_mono' hZ (show T + 3 ≤ T + 4 by omega) (Z := Z)
  omega

include hZ hO hB hBT in
/-- `S_{j,i} = G_j + εI − H_j[i,i]` on a stored `G_j` with entries `≤ Z¹³`. -/
theorem sqM_time (ε : ℚ) (hε : sizeQ ε ≤ Z ^ 1) (Gj : Matrix (Fin o.r) (Fin o.r) ℚ)
    (hG : ∀ q q', sizeQ (Gj q q') ≤ Z ^ 13) (Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (hH : ∀ x y, sizeQ (Hj x y) ≤ Z ^ 1) (i : Fin o.ent.length) :
    (sqM o ε Gj Hj i).time ≤ Z ^ (T + 12) := by
  have hr := r_le o hZ hO
  have hr2 : o.r ≤ Z ^ 2 := nat_up hZ hr (by norm_num)
  have hN := N_le o hZ hO
  unfold sqM
  refine tabP hZ _ _ hr (k := T + 8) (fun q => ?_) (by omega)
  refine tabP hZ _ _ hr (k := T + 5) (fun q' => ?_) (by omega)
  simp only [time_bind, time_ite, time_pure, val_pure, readM_val, addQ, subQ, time_charge,
    val_charge]
  have h1 := rdM hZ Gj q q' hr2 hr2 (T := T) (by omega)
  have h2 : (eqN (q : ℕ) (q' : ℕ)).time ≤ Z ^ T :=
    eqT hZ (a := 1) (by have := q.isLt; omega) (by have := q'.isLt; omega) (by omega)
  have h4 := rdM hZ Hj (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q')) hN hN (T := T)
    (by omega)
  have h3a : (sizeQ (Gj q q') + sizeQ ε + 1) ^ 2 ≤ Z ^ T :=
    opT hZ (B := B) (by omega) (hG q q') (by omega) hε (by omega)
  have h3b : (sizeQ (Gj q q') + sizeQ (0 : ℚ) + 1) ^ 2 ≤ Z ^ T :=
    opT hZ (B := B) (by omega) (hG q q') (by omega) (sz_zero hZ 1) (by omega)
  have h5a : (sizeQ (Gj q q' + ε) +
      sizeQ (Hj (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q'))) + 1) ^ 2 ≤ Z ^ T :=
    opT hZ (B := B) (by omega) (sz_add hZ (hG q q') (sz_up hZ hε (by omega))) (by omega) (hH _ _)
      (by omega)
  have h5b : (sizeQ (Gj q q' + 0) +
      sizeQ (Hj (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q'))) + 1) ^ 2 ≤ Z ^ T :=
    opT hZ (B := B) (by omega) (sz_add hZ (hG q q') (sz_zero hZ 13)) (by omega) (hH _ _)
      (by omega)
  have e8 := eight_mul_le hZ T
  have := pow_mono' hZ (show T + 3 ≤ T + 5 by omega) (Z := Z)
  split_ifs <;> omega

include hZ hO hB hBT in
/-- The value `eᵀ G_t e` on a stored `G_t` with entries `≤ Z¹³`. -/
theorem valqM_time (Gt : Matrix (Fin o.r) (Fin o.r) ℚ) (hG : ∀ q q', sizeQ (Gt q q') ≤ Z ^ 13) :
    (valqM o Gt).time ≤ Z ^ (T + 9) := by
  have hr := r_le o hZ hO
  have hr2 : o.r ≤ Z ^ 2 := nat_up hZ hr (by norm_num)
  have he := e_le o hZ hO
  have hin : ∀ p, sizeQ (∑ p', Gt p p' * o.e p') ≤ Z ^ 18 := fun p =>
    sz_sum (a := 1) (k := 14) hZ _ hr fun p' =>
      sz_mul hZ (hG p p') (sz_up hZ (he p') (by omega))
  unfold valqM
  refine sumP hZ _ hr (k := T + 7) (j := 19) (fun p => ?_) (fun p => ?_) (by omega) (by omega)
  · refine bnd0 hZ (a := T) (b := T + 6) (rdV hZ _ p hr (by omega)) ?_ (by omega) (by omega)
    refine bnd hZ (fun s => sizeQ s ≤ Z ^ 18) (a := T + 5) (b := T) ?_ ?_ (fun s hs => ?_)
      (by omega) (by omega)
    · refine sumP hZ _ hr (k := T + 3) (j := 14) (fun p' => ?_) (fun p' => ?_) (by omega)
        (by omega)
      · simp only [time_bind, readM_val, readV_val]
        have h1 := rdM hZ Gt p p' hr2 hr2 (T := T) (by omega)
        have h2 := rdV hZ o.e p' hr (T := T) (by omega)
        have h3 : (mulQ (Gt p p') (o.e p')).time ≤ Z ^ T :=
          opT hZ (B := B) (by omega) (hG p p') (by omega) (he p') (by omega)
        have := add3_le hZ h1 h2 h3
        have := pow_mono' hZ (show T + 2 ≤ T + 3 by omega) (Z := Z)
        omega
      · simp only [val_bind, readM_val, readV_val, mulQ, val_charge]
        exact sz_mul hZ (hG p p') (sz_up hZ (he p') (by omega))
    · simp only [sumF_val, val_bind, readM_val, readV_val, mulQ, val_charge]
      exact hin p
    · exact opT hZ (B := B) (by omega) (he p) (by omega) hs (by omega)
  · simp only [sumF_val, val_bind, readM_val, readV_val, mulQ, val_charge]
    exact sz_mul hZ (sz_up hZ (he p) (by omega)) (hin p)

include hZ hO hB hBT in
/-- `V_jᵀ y` for `y` with entries `≤ Z^K`, `K + 1 ≤ B`. -/
theorem vtqM_time {K : ℕ} (hK : 1 ≤ K) (hKB : K + 1 ≤ B) (j : ℕ) (y : Fin o.r → ℚ)
    (hy : ∀ p, sizeQ (y p) ≤ Z ^ K) : (vtqM (vmat o j) y).time ≤ Z ^ (T + 8) := by
  have hr := r_le o hZ hO
  have hr2 : o.r ≤ Z ^ 2 := nat_up hZ hr (by norm_num)
  have hN := N_le o hZ hO
  have hv := v_le o hZ hO j
  unfold vtqM
  refine tabP hZ _ _ hN (k := T + 4) (fun a => ?_) (by omega)
  refine sumP hZ _ hr (k := T + 2) (j := K + 1) (fun p => ?_) (fun p => ?_) (by omega)
    (by omega)
  · simp only [time_bind, readM_val, readV_val]
    have h1 := rdM hZ (vmat o j) p a hr2 hN (T := T) (by omega)
    have h2 := rdV hZ y p hr (T := T) (by omega)
    have h3 : (mulQ (vmat o j p a) (y p)).time ≤ Z ^ T :=
      opT hZ (B := B) (by omega) (hv p a) (by omega) (hy p) (by omega)
    have := add3_le hZ h1 h2 h3
    omega
  · simp only [val_bind, readM_val, readV_val, mulQ, val_charge]
    exact sz_mul hZ (sz_up hZ (hv p a) hK) (hy p)

set_option maxHeartbeats 1000000 in
include hZ hO hB hBT in
/-- One entry of the summed cut, on stored tables of bounded entry size. -/
theorem cutEntM_time (t : ℕ) (ht : t ≤ Z) {K : ℕ} (hK : 1 ≤ K) (hKB : K + 25 ≤ B)
    (yp : Fin t → Fin (nH o) → ℚ) (hyp : ∀ j k, sizeQ (yp j k) ≤ Z ^ K)
    (yb : Fin t → Fin o.ent.length → Fin o.r → ℚ) (hyb : ∀ j i k, sizeQ (yb j i k) ≤ Z ^ K)
    (vb : Fin t → Fin t → Fin o.ent.length → Fin (nH o) → ℚ)
    (hvb : ∀ j' j i a, sizeQ (vb j' j i a) ≤ Z ^ (K + 5))
    (ve : Fin t → Fin (nH o) → ℚ) (hve : ∀ j' a, sizeQ (ve j' a) ≤ Z ^ (K + 5))
    (iv : ℚ) (hiv : sizeQ iv ≤ Z ^ 1) (j' : Fin t) (x y : Fin (nH o)) :
    (cutEntM o t yp yb vb ve iv j' x y).time ≤ Z ^ (T + 16) := by
  have ht1 : t ≤ Z ^ 1 := by rw [pow_one]; exact ht
  have hm := m_le o hZ hO
  have hr := r_le o hZ hO
  have hN := N_le o hZ hO
  have hj' := j'.isLt
  have e8 := eight_mul_le hZ T
  have e16 := sixteen_mul_le hZ T
  unfold cutEntM
  refine bndA hZ (fun c1 => sizeQ c1 ≤ Z ^ (K + 5)) (a := T + 6) (b := T + 15) ?_
    (fun c1 hc1 => ?_) (by omega) (by omega)
  · refine sumA hZ _ ht1 (k := T + 4) (j := K + 1) (fun j => ⟨?_, ?_⟩) (by omega) (by omega)
      (by omega)
    · simp only [time_bind, time_ite, time_pure, readV_val, mulQ, time_charge]
      have hj := j.isLt
      have g0 : (eqN (j' : ℕ) (j : ℕ)).time ≤ Z ^ T :=
        eqT hZ (a := 1) (by omega) (by omega) (by omega)
      have h1 := rdV hZ yp j ht1 (T := T) (by omega)
      have h2 := rdV hZ (yp j) x hN (T := T) (by omega)
      have h3 := rdV hZ (yp j) y hN (T := T) (by omega)
      have h4 : (sizeQ (yp j x) + sizeQ (yp j y) + 1) ^ 2 ≤ Z ^ T :=
        opT hZ (B := B) (by omega) (hyp j x) (by omega) (hyp j y) (by omega)
      have := pow_mono' hZ (show T + 3 ≤ T + 4 by omega) (Z := Z)
      split_ifs <;> omega
    · simp only [val_bind, val_ite, val_pure, readV_val, mulQ, val_charge]
      split_ifs
      · exact sz_mul hZ (hyp j x) (hyp j y)
      · exact sz_zero hZ _
  refine bndA hZ (fun c2 => sizeQ c2 ≤ Z ^ (K + 17)) (a := T + 13) (b := T + 14) ?_
    (fun c2 hc2 => ?_) (by omega) (by omega)
  · refine sumA hZ _ ht1 (k := T + 11) (j := K + 13) (fun j => ?_) (by omega) (by omega)
      (by omega)
    refine sumA hZ _ hm (k := T + 9) (j := K + 9) (fun i => ⟨?_, ?_⟩) (by omega) (by omega)
      (by omega)
    · simp only [time_bind, time_ite, time_pure, val_pure, readV_val, mulQ, subQ, time_charge,
        val_charge]
      have hj := j.isLt
      have hi := i.isLt
      have hxd := (x.divNat).isLt
      have hyd := (y.divNat).isLt
      have g1 : (eqN ((j' : ℕ) + 1) (j : ℕ)).time ≤ Z ^ T :=
        eqT hZ (a := 1) (by omega) (by omega) (by omega)
      have g2 : (eqN (j' : ℕ) (j : ℕ)).time ≤ Z ^ T :=
        eqT hZ (a := 1) (by omega) (by omega) (by omega)
      have g3 : (eqN (x.divNat : ℕ) (i : ℕ)).time ≤ Z ^ T :=
        eqT hZ (a := 1) (by omega) (by omega) (by omega)
      have g4 : (eqN (y.divNat : ℕ) (i : ℕ)).time ≤ Z ^ T :=
        eqT hZ (a := 1) (by omega) (by omega) (by omega)
      have r1 := rdV hZ vb j' ht1 (T := T) (by omega)
      have r2 := rdV hZ (vb j') j ht1 (T := T) (by omega)
      have r3 := rdV hZ (vb j' j) i hm (T := T) (by omega)
      have r4 := rdV hZ (vb j' j i) x hN (T := T) (by omega)
      have r5 := rdV hZ (vb j' j i) y hN (T := T) (by omega)
      have r6 := rdV hZ yb j ht1 (T := T) (by omega)
      have r7 := rdV hZ (yb j) i hm (T := T) (by omega)
      have r8 := rdV hZ (yb j i) x.modNat hr (T := T) (by omega)
      have r9 := rdV hZ (yb j i) y.modNat hr (T := T) (by omega)
      have m1 : (sizeQ (vb j' j i x) + sizeQ (vb j' j i y) + 1) ^ 2 ≤ Z ^ T :=
        opT hZ (B := B) (by omega) (hvb j' j i x) (by omega) (hvb j' j i y) (by omega)
      have m2 : (sizeQ (yb j i x.modNat) + sizeQ (yb j i y.modNat) + 1) ^ 2 ≤ Z ^ T :=
        opT hZ (B := B) (by omega) (hyb j i _) (by omega) (hyb j i _) (by omega)
      have hP1 : sizeQ (vb j' j i x * vb j' j i y) ≤ Z ^ (K + 6) :=
        sz_mul hZ (hvb j' j i x) (hvb j' j i y)
      have hP2 : sizeQ (yb j i x.modNat * yb j i y.modNat) ≤ Z ^ (K + 6) :=
        sz_up hZ (sz_mul hZ (hyb j i _) (hyb j i _)) (by omega)
      have hz : sizeQ (0 : ℚ) ≤ Z ^ (K + 6) := sz_zero hZ _
      have s1 : (sizeQ (vb j' j i x * vb j' j i y) + sizeQ (yb j i x.modNat * yb j i y.modNat)
          + 1) ^ 2 ≤ Z ^ T := opT hZ (B := B) (by omega) hP1 (by omega) hP2 (by omega)
      have s2 : (sizeQ (vb j' j i x * vb j' j i y) + sizeQ (0 : ℚ) + 1) ^ 2 ≤ Z ^ T :=
        opT hZ (B := B) (by omega) hP1 (by omega) hz (by omega)
      have s3 : (sizeQ (0 : ℚ) + sizeQ (yb j i x.modNat * yb j i y.modNat) + 1) ^ 2 ≤ Z ^ T :=
        opT hZ (B := B) (by omega) hz (by omega) hP2 (by omega)
      have s4 : (sizeQ (0 : ℚ) + sizeQ (0 : ℚ) + 1) ^ 2 ≤ Z ^ T :=
        opT hZ (B := B) (by omega) hz (by omega) hz (by omega)
      have := pow_mono' hZ (show T + 4 ≤ T + 9 by omega) (Z := Z)
      -- name the charges (keeps `omega` from unfolding `sizeQ`, `Nat.size` when comparing atoms)
      generalize (eqN ((j' : ℕ) + 1) (j : ℕ)).time = A1 at *
      generalize (eqN (j' : ℕ) (j : ℕ)).time = A2 at *
      generalize (eqN (x.divNat : ℕ) (i : ℕ)).time = A3 at *
      generalize (eqN (y.divNat : ℕ) (i : ℕ)).time = A4 at *
      generalize (readV vb j').time = B1 at *
      generalize (readV (vb j') j).time = B2 at *
      generalize (readV (vb j' j) i).time = B3 at *
      generalize (readV (vb j' j i) x).time = B4 at *
      generalize (readV (vb j' j i) y).time = B5 at *
      generalize (readV yb j).time = B6 at *
      generalize (readV (yb j) i).time = B7 at *
      generalize (readV (yb j i) x.modNat).time = B8 at *
      generalize (readV (yb j i) y.modNat).time = B9 at *
      generalize (sizeQ (vb j' j i x) + sizeQ (vb j' j i y) + 1) ^ 2 = M1 at *
      generalize (sizeQ (yb j i x.modNat) + sizeQ (yb j i y.modNat) + 1) ^ 2 = M2 at *
      generalize (sizeQ (vb j' j i x * vb j' j i y) +
        sizeQ (yb j i x.modNat * yb j i y.modNat) + 1) ^ 2 = S1 at *
      generalize (sizeQ (vb j' j i x * vb j' j i y) + sizeQ (0 : ℚ) + 1) ^ 2 = S2 at *
      generalize (sizeQ (0 : ℚ) + sizeQ (yb j i x.modNat * yb j i y.modNat) + 1) ^ 2 = S3 at *
      generalize (sizeQ (0 : ℚ) + sizeQ (0 : ℚ) + 1) ^ 2 = S4 at *
      clear * - g1 g2 g3 g4 r1 r2 r3 r4 r5 r6 r7 r8 r9 m1 m2 s1 s2 s3 s4 e16 this
      split_ifs <;> omega
    · simp only [val_bind, val_ite, val_pure, readV_val, mulQ, subQ, val_charge]
      have hP1 : sizeQ (vb j' j i x * vb j' j i y) ≤ Z ^ (K + 6) :=
        sz_mul hZ (hvb j' j i x) (hvb j' j i y)
      have hP2 : sizeQ (yb j i x.modNat * yb j i y.modNat) ≤ Z ^ (K + 6) :=
        sz_up hZ (sz_mul hZ (hyb j i _) (hyb j i _)) (by omega)
      have hz : sizeQ (0 : ℚ) ≤ Z ^ (K + 6) := sz_zero hZ _
      split_ifs <;> first
        | exact sz_sub hZ hP1 hP2 | exact sz_sub hZ hP1 hz | exact sz_sub hZ hz hP2
        | exact sz_sub hZ hz hz
  · simp only [time_bind, time_ite, time_pure, val_pure, readV_val, mulQ, addQ, time_charge,
      val_charge]
    have h0 : (eqN ((j' : ℕ) + 1) t).time ≤ Z ^ T :=
      eqT hZ (a := 1) (by omega) ht1 (by omega)
    have h1 := rdV hZ ve j' ht1 (T := T) (by omega)
    have h2 := rdV hZ (ve j') x hN (T := T) (by omega)
    have h3 := rdV hZ (ve j') y hN (T := T) (by omega)
    have h4 : (sizeQ (ve j' x) + sizeQ (ve j' y) + 1) ^ 2 ≤ Z ^ T :=
      opT hZ (B := B) (by omega) (hve j' x) (by omega) (hve j' y) (by omega)
    have h5 : (sizeQ c1 + sizeQ c2 + 1) ^ 2 ≤ Z ^ T :=
      opT hZ (B := B) (by omega) hc1 (by omega) hc2 (by omega)
    have hP : sizeQ (ve j' x * ve j' y) ≤ Z ^ (K + 6) := sz_mul hZ (hve j' x) (hve j' y)
    have h6 : (sizeQ iv + sizeQ (ve j' x * ve j' y) + 1) ^ 2 ≤ Z ^ T :=
      opT hZ (B := B) (by omega) hiv (by omega) hP (by omega)
    have h7 : (sizeQ iv + sizeQ (0 : ℚ) + 1) ^ 2 ≤ Z ^ T :=
      opT hZ (B := B) (by omega) hiv (by omega) (sz_zero hZ 1) (by omega)
    have hS : sizeQ (c1 + c2) ≤ Z ^ (K + 20) := sz_add hZ (sz_up hZ hc1 (by omega)) hc2
    have h8 : (sizeQ (c1 + c2) + sizeQ (iv * (ve j' x * ve j' y)) + 1) ^ 2 ≤ Z ^ T :=
      opT hZ (B := B) (by omega) hS (by omega) (sz_mul hZ (sz_up hZ hiv (by omega)) hP) (by omega)
    have h9 : (sizeQ (c1 + c2) + sizeQ (iv * 0) + 1) ^ 2 ≤ Z ^ T :=
      opT hZ (B := B) (by omega) hS (by omega) (sz_mul hZ hiv (sz_zero hZ 1)) (by omega)
    have := pow_mono' hZ (show T + 3 ≤ T + 14 by omega) (Z := Z)
    split_ifs <;> omega

end Pieces

end M2c1

/-! ## 4. The node -/

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

open M2c1

/-- **(v1, sub-node of M2c) M2c1. Time of one separation call** (learner.md §5.3 *Cost*:
"each iteration runs `t + Σ m_j` exact LDLᵀ decompositions of size `≤ N_j`"; `ldlQM` by the K-LA
time bound and the witness bits by `ldlQ_bits`, interface hypotheses).  The conclusion is verbatim
the frozen statement `LOPercNodes.lean:581`; `H_sepQM_val` is verbatim the frozen statement M1d
(`LOPercNodes.lean:509`). -/
theorem sepQM_time_le_proof
    (H_sepQM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ)
      (H : Pt o t),
      (∀ j : ℕ, j ≤ t → ((gListM o t (fun j => vmat o j) H).val).getD j 0 = gq o t H j) ∧
        (∀ (Gj : Matrix (Fin o.r) (Fin o.r) ℚ) (Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
          (i : Fin o.ent.length), (sqM o ε Gj Hj i).val =
            fun q q' => Gj q q' + (if (q : ℕ) = q' then ε else 0) - blk o Hj i q q') ∧
        (∀ Gt : Matrix (Fin o.r) (Fin o.r) ℚ,
          (valqM o Gt).val = ∑ p, o.e p * ∑ p', Gt p p' * o.e p') ∧
        (sepQM o t ε θ' (fun j => vmat o j) H).val = sepQ o t ε θ' H)
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQM n S).time ≤ (n + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t)
      (s : ℕ), sizeQ ε ≤ s → sizeQ θ' ≤ s → (∀ j x y, sizeQ (H j x y) ≤ s) →
      (sepQM o t ε θ' (fun j => vmat o j) H).time ≤ (o.size + t + s + 2) ^ C := by
  obtain ⟨C₀, hW⟩ := hK_ldlQ_bits
  obtain ⟨C₁, hL⟩ := hK_ldlQM_time_le
  refine ⟨2 * (25 * C₀ + 1 + 25) + 14 + 25 * C₁ + 43, ?_⟩
  intro V _ o t ε θ' H s hε hθ hH
  obtain ⟨hGl, hsq, hvq, -⟩ := H_sepQM_val o t ε θ' H
  -- the constants, fixed before the inputs
  obtain ⟨K, hKdef⟩ : ∃ K, K = 25 * C₀ + 1 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = K + 25 := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = 2 * B + 14 + 25 * C₁ := ⟨_, rfl⟩
  rw [show 2 * (25 * C₀ + 1 + 25) + 14 + 25 * C₁ + 43 = T + 43 by omega]
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = o.size + t + s + 2 := ⟨_, rfl⟩
  rw [← hZdef]
  have hZ : 2 ≤ Z := by omega
  have hO : o.size + 1 ≤ Z := by omega
  have ht : t ≤ Z := by omega
  have ht1 : t ≤ Z ^ 1 := by rw [pow_one]; exact ht
  have hs : s ≤ Z := by omega
  have hH1 : ∀ j x y, sizeQ (H j x y) ≤ Z ^ 1 := fun j x y => by
    rw [pow_one]; exact (hH j x y).trans hs
  have hε1 : sizeQ ε ≤ Z ^ 1 := by rw [pow_one]; exact hε.trans hs
  have hθ1 : sizeQ θ' ≤ Z ^ 1 := by rw [pow_one]; exact hθ.trans hs
  have hB : 25 ≤ B := by omega
  have hBT : 2 * B + 14 ≤ T := by omega
  have hK : 1 ≤ K := by omega
  have hKB : K + 25 ≤ B := by omega
  have hm := m_le o hZ hO
  have hr := r_le o hZ hO
  have hN := N_le o hZ hO
  have hr2 : o.r ≤ Z ^ 2 := nat_up hZ hr (by norm_num)
  have hN5 : nH o ≤ Z ^ 5 := nat_up hZ hN (by norm_num)
  have hr23 : o.r ≤ Z ^ 23 := nat_up hZ hr (by norm_num)
  have hZ1 : 2 ≤ Z ^ 1 := by rw [pow_one]; exact hZ
  -- the constraint matrices `S_{j,i}` on the stored `G_j` (value of `sqM`, from M1d)
  have hS19 : ∀ (Gj : Matrix (Fin o.r) (Fin o.r) ℚ), (∀ q q', sizeQ (Gj q q') ≤ Z ^ 13) →
      ∀ (j : Fin t) (i : Fin o.ent.length) (q q' : Fin o.r),
        sizeQ ((sqM o ε Gj (H j) i).val q q') ≤ Z ^ 19 := by
    intro Gj hG j i q q'
    simp only [hsq]
    refine sz_sub (k := 16) hZ ?_ ?_
    · exact sz_add (k := 13) hZ (hG q q') (sz_ite (sz_up hZ hε1 (by omega)) (sz_zero hZ 13))
    · unfold blk
      exact sz_up hZ (hH1 _ _ _) (by omega)
  unfold sepQM
  -- 1. the stored list `[G_0, …, G_t]`
  refine bnd hZ (fun Gl => ∀ j ≤ t, ∀ q q', sizeQ (Gl.getD j 0 q q') ≤ Z ^ 13) (a := T + 24)
    (b := T + 42) (gListM_time o hZ hO hB hBT t H ht hH1) ?_ (fun Gl hGl' => ?_) (by omega)
    (by omega)
  · intro j hj q q'
    rw [hGl j hj]
    exact sz_gq o t H hZ hO hH1 j q q'
  -- 2. `ldlQ` of `sym(H_j)`
  refine bnd hZ (fun rp => ∀ j k, sizeQ (negVec (rp j) k) ≤ Z ^ K) (a := T + 17) (b := T + 41)
    ?_ ?_ (fun rp hrp => ?_) (by omega) (by omega)
  · refine tabP hZ _ _ ht1 (k := T + 14) (fun j => ?_) (by omega)
    refine bnd0 hZ (a := T) (b := T + 13) (rdV hZ _ j ht1 (by omega)) ?_ (by omega) (by omega)
    refine bnd0 hZ (a := T + 12) (b := T) (symQM_time hZ hB hBT hN (H j) (hH1 j) (by omega)) ?_
      (by omega) (by omega)
    refine nat_up hZ (ldlT hZ (k := 5) (by norm_num) hL _ (fun a b => ?_) hN5) (by omega)
    rw [symQM_val]
    exact sz_symQ hZ _ (hH1 j) a b
  · intro j k
    simp only [tabM_val, val_bind, readV_val, symQM_val, ldlQM_val]
    exact sz_up hZ (sz_wit hZ (by norm_num) _ (hW _ _ _ (sz_symQ hZ _ (hH1 j))) hN5 k)
      (by omega)
  -- 3. `ldlQ` of `sym(S_{j,i})`
  refine bnd hZ (fun rb => ∀ j i k, sizeQ (negVec (rb j i) k) ≤ Z ^ K) (a := T + 22)
    (b := T + 40) ?_ ?_ (fun rb hrb => ?_) (by omega) (by omega)
  · refine tabP hZ _ _ ht1 (k := T + 19) (fun j => ?_) (by omega)
    refine tabP hZ _ _ hm (k := T + 16) (fun i => ?_) (by omega)
    have hG : ∀ q q', sizeQ (Gl.getD j 0 q q') ≤ Z ^ 13 := hGl' j (by have := j.isLt; omega)
    refine bnd0 hZ (a := T) (b := T + 15)
      (getLT hZ _ _ _ (a := 1) (by have := j.isLt; rw [pow_one]; omega) (by omega)) ?_
      (by omega) (by omega)
    refine bnd0 hZ (a := T) (b := T + 14) (rdV hZ _ j ht1 (by omega)) ?_ (by omega) (by omega)
    refine bnd0 hZ (a := T + 12) (b := T + 13)
      (sqM_time o hZ hO hB hBT ε hε1 _ hG (H j) (hH1 j) i) ?_ (by omega) (by omega)
    refine bnd0 hZ (a := T + 12) (b := T)
      (symQM_time hZ hB hBT hr2 _ (hS19 _ hG j i) (by omega)) ?_ (by omega) (by omega)
    refine nat_up hZ (ldlT hZ (k := 23) (by norm_num) hL _ (fun a b => ?_) hr23) (by omega)
    rw [symQM_val]
    exact sz_symQ hZ _ (hS19 _ hG j i) a b
  · intro j i k
    simp only [tabM_val, val_bind, readV_val, getL_val', symQM_val, ldlQM_val]
    have hG : ∀ q q', sizeQ (Gl.getD j 0 q q') ≤ Z ^ 13 := hGl' j (by have := j.isLt; omega)
    exact sz_up hZ (sz_wit hZ (by norm_num) _ (hW _ _ _ (sz_symQ hZ _ (hS19 _ hG j i))) hr23 k)
      (by omega)
  -- 4. `G_t`
  refine bnd hZ (fun Gt => ∀ q q', sizeQ (Gt q q') ≤ Z ^ 13) (a := T) (b := T + 39)
    (getLT hZ _ _ _ (a := 1) (by rw [pow_one]; omega) (by omega)) (fun q q' => hGl' t le_rfl q q')
    (fun Gt hGt => ?_) (by omega) (by omega)
  -- 5. the value `eᵀ G_t e`
  refine bnd hZ (fun v => sizeQ v ≤ Z ^ 23) (a := T + 9) (b := T + 38)
    (valqM_time o hZ hO hB hBT Gt hGt) ?_ (fun v hv => ?_) (by omega) (by omega)
  · show sizeQ (valqM o Gt).val ≤ Z ^ 23
    rw [hvq Gt]
    exact sz_sum (a := 1) (k := 19) hZ _ hr fun p =>
      sz_mul hZ (sz_up hZ (e_le o hZ hO p) (by omega))
        (sz_sum (a := 1) (k := 14) hZ _ hr fun p' =>
          sz_mul hZ (hGt p p') (sz_up hZ (e_le o hZ hO p') (by omega)))
  -- 6. the comparison with `θ'`
  refine bnd0 hZ (a := T) (b := T + 37) (opT hZ (B := B) (by omega) hv (by omega) hθ1 (by omega))
    ?_ (by omega) (by omega)
  -- 7. the indicator `iv ∈ {0, 1}` (a join point of the do-elaboration)
  refine jpT _ (1 : ℚ) (0 : ℚ) _ (fun iv => sizeQ iv ≤ Z ^ 1) (sz_one hZ 1 le_rfl) (sz_zero hZ 1)
    (fun iv hiv => ?_)
  -- 8. `Σ_j negInd`
  refine bndA hZ (fun s1 => sizeQ s1 ≤ Z ^ 5) (a := T + 2) (b := T + 36) ?_ (fun s1 hs1 => ?_)
    (by omega) (by omega)
  · refine sumA hZ _ ht1 (k := T) (j := 1) (fun j => ⟨?_, ?_⟩) (by omega) (by omega) (by omega)
    · simp only [time_bind, negIndM_time, Nat.add_zero]
      exact rdV hZ _ j ht1 (by omega)
    · simp only [val_bind, readV_val, negIndM_val]
      exact (sizeQ_negInd_le _).trans hZ1
  -- 9. `Σ_j Σ_i negInd`
  refine bndA hZ (fun s2 => sizeQ s2 ≤ Z ^ 9) (a := T + 5) (b := T + 35) ?_ (fun s2 hs2 => ?_)
    (by omega) (by omega)
  · refine sumA hZ _ ht1 (k := T + 3) (j := 5) (fun j => ?_) (by omega) (by omega) (by omega)
    refine sumA hZ _ hm (k := T + 1) (j := 1) (fun i => ⟨?_, ?_⟩) (by omega) (by omega)
      (by omega)
    · simp only [time_bind, readV_val, negIndM_time, Nat.add_zero]
      have := rdV hZ rb j ht1 (T := T) (by omega)
      have := rdV hZ (rb j) i hm (T := T) (by omega)
      have := two_mul_le hZ T
      omega
    · simp only [val_bind, readV_val, negIndM_val]
      exact (sizeQ_negInd_le _).trans hZ1
  -- 10, 11. the indicator sum
  refine bnd hZ (fun s12 => sizeQ s12 ≤ Z ^ 12) (a := T) (b := T + 34)
    (opT hZ (B := B) (by omega) hs1 (by omega) hs2 (by omega)) ?_ (fun s12 hs12 => ?_) (by omega)
    (by omega)
  · exact sz_add hZ (sz_up hZ hs1 (by omega)) hs2
  refine bnd hZ (fun ind => sizeQ ind ≤ Z ^ 15) (a := T) (b := T + 33)
    (opT hZ (B := B) (by omega) hs12 (by omega) hiv (by omega)) ?_ (fun ind hind => ?_) (by omega)
    (by omega)
  · exact sz_add hZ hs12 (sz_up hZ hiv (by omega))
  -- 12. the test `0 < ind`
  refine bnd0 hZ (a := T) (b := T + 32)
    (opT hZ (B := B) (by omega) (sz_zero hZ 1) (by omega) hind (by omega)) ?_ (by omega) (by omega)
  -- 13. the branch (`pure none` costs nothing)
  refine iteT _ ?_ (Nat.zero_le _)
  -- the witnesses `y` of `H_j ⪰ 0`
  refine bnd hZ (fun yp => ∀ j k, sizeQ (yp j k) ≤ Z ^ K) (a := T + 4) (b := T + 31) ?_ ?_
    (fun yp hyp => ?_) (by omega) (by omega)
  · refine tabP hZ _ _ ht1 (k := T + 1) (fun j => ?_) (by omega)
    refine bnd0 hZ (a := T) (b := T) (rdV hZ _ j ht1 (by omega)) ((negVecM_time _).trans ?_)
      (by omega) (by omega)
    have : 2 * Z ^ 2 ≤ Z ^ 3 := two_mul_le hZ 2
    have := one_le_pow' hZ 2
    exact nat_up hZ (a := 3) (by omega) (by omega)
  · intro j k
    simp only [tabM_val, val_bind, readV_val, negVecM_val]
    exact hrp j k
  -- the witnesses `y` of `S_{j,i} ⪰ 0`
  refine bnd hZ (fun yb => ∀ j i k, sizeQ (yb j i k) ≤ Z ^ K) (a := T + 8) (b := T + 30) ?_ ?_
    (fun yb hyb => ?_) (by omega) (by omega)
  · refine tabP hZ _ _ ht1 (k := T + 5) (fun j => ?_) (by omega)
    refine tabP hZ _ _ hm (k := T + 2) (fun i => ?_) (by omega)
    refine bnd0 hZ (a := T) (b := T + 1) (rdV hZ _ j ht1 (by omega)) ?_ (by omega) (by omega)
    refine bnd0 hZ (a := T) (b := T) (rdV hZ _ i hm (by omega)) ((negVecM_time _).trans ?_)
      (by omega) (by omega)
    have : 2 * Z ^ 1 ≤ Z ^ 2 := two_mul_le hZ 1
    exact nat_up hZ (a := 2) (by omega) (by omega)
  · intro j i k
    simp only [tabM_val, val_bind, readV_val, negVecM_val]
    exact hrb j i k
  -- `V_{j'}ᵀ y` for every witness of `S_{j,i}`
  refine bnd hZ (fun vb => ∀ j' j i a, sizeQ (vb j' j i a) ≤ Z ^ (K + 5)) (a := T + 20)
    (b := T + 29) ?_ ?_ (fun vb hvb => ?_) (by omega) (by omega)
  · refine tabP hZ _ _ ht1 (k := T + 17) (fun j' => ?_) (by omega)
    refine tabP hZ _ _ ht1 (k := T + 14) (fun j => ?_) (by omega)
    refine tabP hZ _ _ hm (k := T + 11) (fun i => ?_) (by omega)
    refine bnd0 hZ (a := T) (b := T + 10) (rdV hZ _ j' ht1 (by omega)) ?_ (by omega) (by omega)
    refine bnd0 hZ (a := T) (b := T + 9) (rdV hZ _ j ht1 (by omega)) ?_ (by omega) (by omega)
    refine bnd0 hZ (a := T) (b := T + 8) (rdV hZ _ i hm (by omega)) ?_ (by omega) (by omega)
    exact vtqM_time o hZ hO hB hBT hK (by omega) (j' : ℕ) _ (fun p => hyb j i p)
  · intro j' j i a
    simp only [tabM_val, val_bind, readV_val, vtqM_val]
    exact sz_vtq o hZ hK hO _ _ (hyb j i) a
  -- `V_{j'}ᵀ e`
  refine bnd hZ (fun ve => ∀ j' a, sizeQ (ve j' a) ≤ Z ^ (K + 5)) (a := T + 12) (b := T + 28)
    ?_ ?_ (fun ve hve => ?_) (by omega) (by omega)
  · refine tabP hZ _ _ ht1 (k := T + 9) (fun j' => ?_) (by omega)
    refine bnd0 hZ (a := T) (b := T + 8) (rdV hZ _ j' ht1 (by omega)) ?_ (by omega) (by omega)
    exact vtqM_time o hZ hO hB hBT hK (by omega) (j' : ℕ) _
      (fun p => sz_up hZ (e_le o hZ hO p) hK)
  · intro j' a
    simp only [tabM_val, val_bind, readV_val, vtqM_val]
    exact sz_vtq o hZ hK hO _ _ (fun p => sz_up hZ (e_le o hZ hO p) hK) a
  -- the summed cut, entry by entry
  refine bnd0 hZ (a := T + 27) (b := 0) ?_ (Nat.zero_le _) (by omega) (by omega)
  refine tabP hZ _ _ ht1 (k := T + 24) (fun j' => ?_) (by omega)
  refine tabP hZ _ _ hN (k := T + 20) (fun x => ?_) (by omega)
  refine tabP hZ _ _ hN (k := T + 16) (fun y => ?_) (by omega)
  exact cutEntM_time o hZ hO hB hBT t ht hK hKB yp hyp yb hyb vb hvb ve hve iv hiv j' x y

end Node

end CritFPTAS.LOPerc.N
