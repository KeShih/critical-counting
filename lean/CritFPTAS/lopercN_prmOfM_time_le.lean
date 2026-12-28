import CritFPTAS.LOPercLemmas

/-!
# loperc node M2b `prmOfM_time_le` (time of the parameter mirror)

Frozen statement: `LOPercNodes.lean:571` (`CritFPTAS.LOPerc.prmOfM_time_le`, node M2b, v1 sub-node of
M2; skeleton v1 frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §4, §12.  `may_assume` (`prmOfM_val`, `prm_bits`): **not
used**.  The only hypothesis is the frozen statement's own K-LA interface hypothesis
`hK_sqrtM_time_le` (verbatim from `KLANodes.lean` `sqrtM_time_le`).

Source (docstring of the frozen statement): "the only reads of `η₀` are `divQ 1 η₀` and `ceilQ`,
which cost `≤ (sizeQ η₀ + 4)²`; everything else has bits polynomial in
`size o + t + ⌈η₀⁻¹⌉₊`; `sqrtHiM` by the K-LA bound `sqrtM_time_le`, interface hypothesis".

## Proof

* **Step lemmas** (`pmt_add`, `pmt_mul`, `pmt_div`, `pmt_ceil`, `pmt_cast`, `pmt_addN`,
  `pmt_clog2`): one priced primitive followed by a continuation.  If its operands have sizes
  `≤ A`, `≤ B` and `A + B + 1 ≤ M`, it costs `≤ M²`, and the continuation is run on a fresh value
  whose size bound is the old-project size lemma (`sizeQ_add_le`, `sizeQ_mul_le`, `sizeQ_div_le`,
  `size_ceil_le`, `sizeQ_natCast`, `size_add_le`).  The bound is carried as an accumulated charge
  `U`, so a chain of `n` steps ends with `U = M² + … + M²` (no metavariables, no term blow-up).
* **`mkPrmM`** (`pmt_mkPrmM_time`): the 60 priced operations of `mkPrmM` in order; every operand
  size is a fixed linear form in `Y = sizeQ η₀ + size cn + size t + size r + size m + size N + 1`,
  and `≤ 2000·Y`.  Time `≤ 60 M²` with `M = 2000·Y`.  (The bits of the sanitized `η = 1/⌈1/η₀⌉₊`
  are bounded through `sizeQ η₀` here, which the target bound carries; the side conditions are
  closed by `omega` in the context `{hM}` only.)
* **`cOM`** (`pmt_sumsq`, `pmt_cOM`): the two squared norms by `sumF_time_sz`/`sizeQ_sumF_le`
  (`r ≤ size o` summands of size `≤ 2 size o`), the two `sqrtHiM` by the interface bound with
  `s = sumSz (size o) (2 size o)`, `maxQM` = one `ltQ`, `ceilQ`; output `size (cOM o).val ≤ 4s + 105`.
* **Assembly**: `prmOfM = cOM >>= mkPrmM`.  With `X = size o + t + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2 ≥ 2`:
  `s ≤ 8X²`, `M ≤ 130000·X²`, every polynomial piece `≤ c·X⁶`, `(s+2)^C₀ ≤ X^{6C₀}`, and the total
  `≤ 2⁴¹·X^{6C₀+6} ≤ X^{6C₀+47}`.  `C = 6 C₀ + 47`.

Reused (exact names): `CriticalCounting.Ising.Cost.{sizeQ_add_le, sizeQ_mul_le, sizeQ_div_le,
sizeQ_natCast, sizeQ_one, size_ceil_le, size_add_le, size_mul_le, size_le_self}` and the TimeM
primitives `addQ mulQ divQ ceilQ castQ addN clog2 ltQ` (`Ising/Cost/TimeM.lean`);
`CriticalCounting.Walks.Cost.{sumF, sumSz, sumF_time_sz, sizeQ_sumF_le}` (`HCBase`, `HCLevelBase`);
`CriticalCounting.Walks.Solve.readV`; `CritFPTAS.KLA.{sqrtHiM_val, sizeQ_sqrtLo_le}`;
`CritFPTAS.LOT.{sizeQ_f_le, sizeQ_e_le}` (root `LinOracleTBasic`); `CritFPTAS.LOPerc.maxQM_val`
(`LOPercLemmas`); Mathlib `Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`, `Nat.le_self_pow`,
`Nat.mul_le_mul`, `pow_mul`, `pow_add`.  Pattern: old `Ising/Cost/Params.lean` `depthM_time_le`
(per-operation `(size+…)² ≤ Q` and `omega`), made modular by the step lemmas.

No `sorry`, no new axiom; no hypothesis beyond the frozen statement.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

section PMT

variable {β : Type}

/-- **Step lemma (`addQ`).** One priced addition whose operands have sizes `≤ A`, `≤ B` with
`A + B + 1 ≤ M` costs `≤ M²`; the continuation sees a value of size `≤ 2(A+B)+1` (`sizeQ_add_le`).
The accumulated charge `U` grows by `M²`. -/
theorem pmt_add {k : ℚ → TimeM β} {a b : ℚ} {A B M U T : ℕ}
    (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B) (hM : A + B + 1 ≤ M)
    (hk : ∀ v, sizeQ v ≤ 2 * (A + B) + 1 → (k v).time + (U + M ^ 2) ≤ T) :
    (addQ a b >>= k).time + U ≤ T := by
  have h1 := hk (a + b) ((sizeQ_add_le a b).trans (by omega))
  have h2 : (sizeQ a + sizeQ b + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  show (sizeQ a + sizeQ b + 1) ^ 2 + (k (a + b)).time + U ≤ T
  omega

/-- **Step lemma (`mulQ`)**, result size `≤ A + B` (`sizeQ_mul_le`). -/
theorem pmt_mul {k : ℚ → TimeM β} {a b : ℚ} {A B M U T : ℕ}
    (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B) (hM : A + B + 1 ≤ M)
    (hk : ∀ v, sizeQ v ≤ A + B → (k v).time + (U + M ^ 2) ≤ T) :
    (mulQ a b >>= k).time + U ≤ T := by
  have h1 := hk (a * b) ((sizeQ_mul_le a b).trans (by omega))
  have h2 : (sizeQ a + sizeQ b + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  show (sizeQ a + sizeQ b + 1) ^ 2 + (k (a * b)).time + U ≤ T
  omega

/-- **Step lemma (`divQ`)**, result size `≤ A + B` (`sizeQ_div_le`). -/
theorem pmt_div {k : ℚ → TimeM β} {a b : ℚ} {A B M U T : ℕ}
    (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B) (hM : A + B + 1 ≤ M)
    (hk : ∀ v, sizeQ v ≤ A + B → (k v).time + (U + M ^ 2) ≤ T) :
    (divQ a b >>= k).time + U ≤ T := by
  have h1 := hk (a / b) ((sizeQ_div_le a b).trans (by omega))
  have h2 : (sizeQ a + sizeQ b + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  show (sizeQ a + sizeQ b + 1) ^ 2 + (k (a / b)).time + U ≤ T
  omega

/-- **Step lemma (`ceilQ`)**, result bit length `≤ A + 1` (`size_ceil_le`). -/
theorem pmt_ceil {k : ℕ → TimeM β} {x : ℚ} {A M U T : ℕ}
    (hx : sizeQ x ≤ A) (hM : A + 1 ≤ M)
    (hk : ∀ n, Nat.size n ≤ A + 1 → (k n).time + (U + M ^ 2) ≤ T) :
    (ceilQ x >>= k).time + U ≤ T := by
  have h1 := hk ⌈x⌉₊ ((size_ceil_le x).trans (by omega))
  have h2 : (sizeQ x + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  show (sizeQ x + 1) ^ 2 + (k ⌈x⌉₊).time + U ≤ T
  omega

/-- **Step lemma (`castQ`)**: cost `size n + 1 ≤ M ≤ M²`, result size `size n + 1`
(`sizeQ_natCast`). -/
theorem pmt_cast {k : ℚ → TimeM β} {n : ℕ} {A M U T : ℕ}
    (hn : Nat.size n ≤ A) (hM : A + 1 ≤ M)
    (hk : ∀ v, sizeQ v ≤ A + 1 → (k v).time + (U + M ^ 2) ≤ T) :
    (castQ n >>= k).time + U ≤ T := by
  have h1 := hk (n : ℚ) (by rw [sizeQ_natCast]; omega)
  have h2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  show (sizeN n + 1) + (k (n : ℚ)).time + U ≤ T
  unfold sizeN
  omega

/-- **Step lemma (`addN`)**: cost `size a + size b + 1 ≤ M ≤ M²`, result bit length
`≤ A + B + 1` (`size_add_le`). -/
theorem pmt_addN {k : ℕ → TimeM β} {a b : ℕ} {A B M U T : ℕ}
    (ha : Nat.size a ≤ A) (hb : Nat.size b ≤ B) (hM : A + B + 1 ≤ M)
    (hk : ∀ n, Nat.size n ≤ A + B + 1 → (k n).time + (U + M ^ 2) ≤ T) :
    (addN a b >>= k).time + U ≤ T := by
  have h1 := hk (a + b) ((size_add_le a b).trans (by omega))
  have h2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  show (sizeN a + sizeN b + 1) + (k (a + b)).time + U ≤ T
  unfold sizeN
  omega

/-- **Step lemma (`clog2`)**: cost `(size n + 1)² ≤ M²` (the value is not read again). -/
theorem pmt_clog2 {k : ℕ → TimeM β} {n : ℕ} {A M U T : ℕ}
    (hn : Nat.size n ≤ A) (hM : A + 1 ≤ M)
    (hk : ∀ c, (k c).time + (U + M ^ 2) ≤ T) :
    (clog2 n >>= k).time + U ≤ T := by
  have h1 := hk (Nat.clog 2 n)
  have h2 : (sizeN n + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by unfold sizeN; omega) 2
  show (sizeN n + 1) ^ 2 + (k (Nat.clog 2 n)).time + U ≤ T
  omega

/-- **Time of `mkPrmM`.** Every one of the 60 priced operations has operands of size
`≤ 2000·Y`, `Y = sizeQ η₀ + size cn + size t + size r + size m + size N + 1` (all intermediate sizes
are fixed linear forms in these input sizes; the two reads of `η₀` are `divQ 1 η₀` and `ceilQ`),
so the total is `≤ 60 M²` for every `M ≥ 2000·Y`. -/
theorem pmt_mkPrmM_time (cn m r N t : ℕ) (η₀ : ℚ) (M : ℕ)
    (hM : 2000 * (sizeQ η₀ + Nat.size cn + Nat.size t + Nat.size r + Nat.size m + Nat.size N + 1)
      ≤ M) :
    (mkPrmM cn m r N t η₀).time ≤ 60 * M ^ 2 := by
  have s1 : sizeQ (1 : ℚ) ≤ 2 := by decide
  have s2 : sizeQ (2 : ℚ) ≤ 3 := by decide
  have s4 : sizeQ (4 : ℚ) ≤ 4 := by decide
  have s9 : sizeQ (9 : ℚ) ≤ 5 := by decide
  have s16 : sizeQ (16 : ℚ) ≤ 6 := by decide
  have s18 : sizeQ (18 : ℚ) ≤ 6 := by decide
  have s20 : sizeQ (20 : ℚ) ≤ 6 := by decide
  have s24 : sizeQ (24 : ℚ) ≤ 6 := by decide
  have s64 : sizeQ (64 : ℚ) ≤ 8 := by decide
  have s512 : sizeQ (512 : ℚ) ≤ 11 := by decide
  have z1 : Nat.size 1 ≤ 1 := by decide
  have key : (mkPrmM cn m r N t η₀).time + 0 ≤ 60 * M ^ 2 := by
    unfold mkPrmM
    refine pmt_div (M := M) s1 le_rfl (by clear * - hM; omega) fun iη hiη => ?_
    refine pmt_ceil (M := M) hiη (by clear * - hM; omega) fun cη hcη => ?_
    refine pmt_cast (M := M) hcη (by clear * - hM; omega) fun cηq hcηq => ?_
    refine pmt_div (M := M) s1 hcηq (by clear * - hM; omega) fun η hη => ?_
    refine pmt_cast (M := M) le_rfl (by clear * - hM; omega) fun c hc => ?_
    refine pmt_cast (M := M) le_rfl (by clear * - hM; omega) fun tq htq => ?_
    refine pmt_cast (M := M) le_rfl (by clear * - hM; omega) fun rq hrq => ?_
    refine pmt_cast (M := M) le_rfl (by clear * - hM; omega) fun mq hmq => ?_
    refine pmt_cast (M := M) le_rfl (by clear * - hM; omega) fun Nq hNq => ?_
    refine pmt_add (M := M) htq s1 (by clear * - hM; omega) fun t1 ht1 => ?_
    refine pmt_add (M := M) hrq s1 (by clear * - hM; omega) fun r1 hr1 => ?_
    refine pmt_add (M := M) hmq s1 (by clear * - hM; omega) fun m1 hm1 => ?_
    refine pmt_div (M := M) s1 ht1 (by clear * - hM; omega) fun it hit => ?_
    refine pmt_add (M := M) s1 hit (by clear * - hM; omega) fun θ hθ => ?_
    refine pmt_mul (M := M) s24 hc (by clear * - hM; omega) fun a1 ha1 => ?_
    refine pmt_mul (M := M) ha1 ht1 (by clear * - hM; omega) fun a2 ha2 => ?_
    refine pmt_mul (M := M) ha2 hr1 (by clear * - hM; omega) fun a3 ha3 => ?_
    refine pmt_div (M := M) hη ha3 (by clear * - hM; omega) fun σ hσ => ?_
    refine pmt_mul (M := M) hσ hσ (by clear * - hM; omega) fun ε hε => ?_
    refine pmt_mul (M := M) hc hc (by clear * - hM; omega) fun c2 hc2 => ?_
    refine pmt_mul (M := M) hc2 hc2 (by clear * - hM; omega) fun c4 hc4 => ?_
    refine pmt_mul (M := M) s18 hc4 (by clear * - hM; omega) fun B hB => ?_
    refine pmt_mul (M := M) hη hη (by clear * - hM; omega) fun η2 hη2 => ?_
    refine pmt_mul (M := M) s64 hB (by clear * - hM; omega) fun b64 hb64 => ?_
    refine pmt_div (M := M) hη2 hb64 (by clear * - hM; omega) fun lam hlam => ?_
    refine pmt_mul (M := M) hlam hε (by clear * - hM; omega) fun le hle => ?_
    refine pmt_mul (M := M) hθ hθ (by clear * - hM; omega) fun θ2 hθ2 => ?_
    refine pmt_add (M := M) s1 hθ2 (by clear * - hM; omega) fun th1 hth1 => ?_
    refine pmt_mul (M := M) s2 hth1 (by clear * - hM; omega) fun th2 hth2 => ?_
    refine pmt_div (M := M) hle hth2 (by clear * - hM; omega) fun ρ hρ => ?_
    refine pmt_mul (M := M) s20 ht1 (by clear * - hM; omega) fun R1 hR1 => ?_
    refine pmt_mul (M := M) hR1 hm1 (by clear * - hM; omega) fun R2 hR2 => ?_
    refine pmt_mul (M := M) hR2 hr1 (by clear * - hM; omega) fun R3 hR3 => ?_
    refine pmt_mul (M := M) hR3 hc2 (by clear * - hM; omega) fun R hR => ?_
    refine pmt_mul (M := M) hρ hρ (by clear * - hM; omega) fun ρ2 hρ2 => ?_
    refine pmt_mul (M := M) s16 hR (by clear * - hM; omega) fun R16 hR16 => ?_
    refine pmt_div (M := M) hρ2 hR16 (by clear * - hM; omega) fun ζ hζ => ?_
    refine pmt_mul (M := M) htq hNq (by clear * - hM; omega) fun n1 hn1 => ?_
    refine pmt_mul (M := M) hn1 hNq (by clear * - hM; omega) fun n2 hn2 => ?_
    refine pmt_add (M := M) hn2 s1 (by clear * - hM; omega) fun n3 hn3 => ?_
    refine pmt_div (M := M) hn3 hζ (by clear * - hM; omega) fun n4 hn4 => ?_
    refine pmt_ceil (M := M) hn4 (by clear * - hM; omega) fun Ng hNg => ?_
    refine pmt_mul (M := M) hR hR (by clear * - hM; omega) fun RR hRR => ?_
    refine pmt_mul (M := M) s4 hRR (by clear * - hM; omega) fun R4 hR4 => ?_
    refine pmt_div (M := M) hR4 hρ2 (by clear * - hM; omega) fun k1 hk1 => ?_
    refine pmt_ceil (M := M) hk1 (by clear * - hM; omega) fun K hK => ?_
    refine pmt_div (M := M) hη2 s64 (by clear * - hM; omega) fun δb hδb => ?_
    refine pmt_div (M := M) hB hδb (by clear * - hM; omega) fun h1 hh1 => ?_
    refine pmt_ceil (M := M) hh1 (by clear * - hM; omega) fun h2 hh2 => ?_
    refine pmt_addN (M := M) hh2 z1 (by clear * - hM; omega) fun Hb hHb => ?_
    refine pmt_clog2 (M := M) hHb (by clear * - hM; omega) fun nb => ?_
    refine pmt_add (M := M) hc2 s1 (by clear * - hM; omega) fun g1 hg1 => ?_
    refine pmt_mul (M := M) s9 hg1 (by clear * - hM; omega) fun Γ hΓ => ?_
    refine pmt_div (M := M) hle s2 (by clear * - hM; omega) fun e1 he1 => ?_
    refine pmt_mul (M := M) he1 hη2 (by clear * - hM; omega) fun e2 he2 => ?_
    refine pmt_add (M := M) hΓ s1 (by clear * - hM; omega) fun Γ1 hΓ1 => ?_
    refine pmt_mul (M := M) s512 hB (by clear * - hM; omega) fun d1 hd1 => ?_
    refine pmt_mul (M := M) hd1 hΓ1 (by clear * - hM; omega) fun d2 hd2 => ?_
    refine pmt_div (M := M) he2 hd2 (by clear * - hM; omega) fun τ hτ => ?_
    refine pmt_div (M := M) hη s16 (by clear * - hM; omega) fun τa hτa => ?_
    show 0 + _ ≤ _
    clear * -
    generalize M ^ 2 = Q
    omega

  rw [Nat.add_zero] at key
  exact key


/-- Time of `maxQM`: one comparison. -/
theorem pmt_maxQM_time (a b : ℚ) : (maxQM a b).time = (sizeQ a + sizeQ b + 1) ^ 2 := by
  unfold maxQM
  by_cases h : a < b <;> simp [h, ltQ]

/-- `maxQ` returns one of its arguments. -/
theorem pmt_sizeQ_maxQ (a b : ℚ) : sizeQ (maxQ a b) ≤ sizeQ a + sizeQ b := by
  unfold maxQ; split_ifs <;> omega

/-- Size of the upper bracket `sqrtHi x 1 = sqrtLo x 1 + 1` (`sizeQ_sqrtLo_le`, `sizeQ_add_le`). -/
theorem pmt_sizeQ_sqrtHi (x : ℚ) : sizeQ (sqrtHi x 1) ≤ 2 * sizeQ x + 51 := by
  have h1 := sizeQ_add_le (sqrtLo x 1) 1
  have h2 := sizeQ_sqrtLo_le x 1
  rw [sizeQ_one] at h1 h2
  show sizeQ (sqrtLo x 1 + 1) ≤ _
  omega

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

open CriticalCounting.Walks.Solve (readV)
open CriticalCounting.Walks.Cost (sumF sumSz sumF_time_sz sizeQ_sumF_le)

/-- **The squared norm `Σ_p g_p²`** (the two `sumF` of `cOM`): `r ≤ size o` summands, each a
`readV` and a `mulQ` of cost `≤ size o + (2 size o + 1)²` and size `≤ 2 size o`; time by the old
`sumF_time_sz` (clearing denominators), size by `sizeQ_sumF_le`. -/
theorem pmt_sumsq (o : ObjRepT V d) (g : Fin o.r → ℚ) (hg : ∀ p, sizeQ (g p) ≤ o.size) :
    (sumF (fun p => do
        let x ← readV g p
        mulQ x x)).time ≤
      o.size * ((o.size + (2 * o.size + 1) ^ 2) + (2 * sumSz o.size (2 * o.size) + 1) ^ 2) ∧
    sizeQ (sumF (fun p => do
        let x ← readV g p
        mulQ x x)).val ≤ sumSz o.size (2 * o.size) := by
  have hr : o.r ≤ o.size := by unfold ObjRepT.size; omega
  have hc : ∀ p : Fin o.r, (readV g p >>= fun x => mulQ x x).time ≤
      o.size + (2 * o.size + 1) ^ 2 := fun p => by
    show (p.val + 1) + (sizeQ (g p) + sizeQ (g p) + 1) ^ 2 ≤ _
    have h1 := p.isLt
    have h2 := hg p
    have h3 : (sizeQ (g p) + sizeQ (g p) + 1) ^ 2 ≤ (2 * o.size + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have hs : ∀ p : Fin o.r, sizeQ (readV g p >>= fun x => mulQ x x).val ≤ 2 * o.size := fun p => by
    show sizeQ (g p * g p) ≤ _
    have h1 := sizeQ_mul_le (g p) (g p)
    have h2 := hg p
    omega
  exact ⟨sumF_time_sz _ hr hc hs, sizeQ_sumF_le _ hs hr⟩

/-- **Time and output bit length of `cOM`** (K-LA `sqrtHiM` by the interface bound with
`s = sumSz (size o) (2 size o)`). -/
theorem pmt_cOM (C0 : ℕ) (hC0 : ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C0) (o : ObjRepT V d) :
    (cOM o).time ≤ 2 * (o.size * ((o.size + (2 * o.size + 1) ^ 2) +
        (2 * sumSz o.size (2 * o.size) + 1) ^ 2)) + 2 * (sumSz o.size (2 * o.size) + 2) ^ C0 +
        3 * (4 * sumSz o.size (2 * o.size) + 105) ^ 2 ∧
      Nat.size (cOM o).val ≤ 4 * sumSz o.size (2 * o.size) + 105 := by
  obtain ⟨hFt, hFs⟩ := pmt_sumsq o o.f (CritFPTAS.LOT.sizeQ_f_le o)
  obtain ⟨hGt, hGs⟩ := pmt_sumsq o o.e (CritFPTAS.LOT.sizeQ_e_le o)
  have h4 : 4 ≤ sumSz o.size (2 * o.size) := by unfold sumSz; omega
  unfold cOM
  generalize sumF (fun p => do
    let x ← readV o.f p
    mulQ x x) = A at hFt hFs ⊢
  generalize sumF (fun p => do
    let x ← readV o.e p
    mulQ x x) = B at hGt hGs ⊢
  simp only [time_bind, val_bind, pmt_maxQM_time, maxQM_val, sqrtHiM_val, ceilQ, time_charge,
    val_charge]
  generalize sumSz o.size (2 * o.size) = s at *
  have hτ : sizeQ (1 : ℚ) ≤ s := by rw [sizeQ_one]; omega
  have u1 := hC0 s A.val 1 hFs hτ
  have u2 := hC0 s B.val 1 hGs hτ
  generalize A.val = sf at *
  generalize B.val = se at *
  have v1 := pmt_sizeQ_sqrtHi sf
  have v2 := pmt_sizeQ_sqrtHi se
  have v3 := pmt_sizeQ_maxQ (sqrtHi sf 1) (sqrtHi se 1)
  have v4 := pmt_sizeQ_maxQ 1 (maxQ (sqrtHi sf 1) (sqrtHi se 1))
  have v5 := size_ceil_le (maxQ 1 (maxQ (sqrtHi sf 1) (sqrtHi se 1)))
  rw [sizeQ_one] at v4
  have w1 : (sizeQ (sqrtHi sf 1) + sizeQ (sqrtHi se 1) + 1) ^ 2 ≤ (4 * s + 105) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have w2 : (sizeQ (1 : ℚ) + sizeQ (maxQ (sqrtHi sf 1) (sqrtHi se 1)) + 1) ^ 2 ≤
      (4 * s + 105) ^ 2 := Nat.pow_le_pow_left (by rw [sizeQ_one]; omega) 2
  have w3 : (sizeQ (maxQ 1 (maxQ (sqrtHi sf 1) (sqrtHi se 1))) + 1) ^ 2 ≤ (4 * s + 105) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  constructor
  · omega
  · omega

end Obj

end PMT

section Main

variable {V : Type} [DecidableEq V] {d : ℕ}

open CriticalCounting.Walks.Cost (sumSz)

/-- **[PROVED] M2b. Time of the parameter mirror** (frozen statement `prmOfM_time_le`, verbatim). -/
theorem prmOfM_time_le_proof
    (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (prmOfM o t η₀).time ≤ (o.size + t + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨C0, hC0⟩ := hK_sqrtM_time_le
  refine ⟨6 * C0 + 47, fun V _ o t η₀ _ => ?_⟩
  obtain ⟨hct, hcv⟩ := pmt_cOM C0 (fun s x τ h1 h2 => (hC0 s x τ h1 h2).1) o
  have hmk := pmt_mkPrmM_time (cOM o).val o.ent.length o.r (nH o) t η₀ _ le_rfl
  simp only [prmOfM, time_bind]
  generalize (mkPrmM (cOM o).val o.ent.length o.r (nH o) t η₀).time = T2 at hmk ⊢
  generalize (cOM o).time = T1 at hct ⊢
  generalize (cOM o).val = cn at hcv hmk
  generalize hMdef : 2000 * (sizeQ η₀ + Nat.size cn + Nat.size t + Nat.size o.r +
    Nat.size o.ent.length + Nat.size (nH o) + 1) = M at hmk
  -- the input sizes
  have hr : o.r ≤ o.size := by unfold ObjRepT.size; omega
  have hm : o.ent.length ≤ o.size := by unfold ObjRepT.size; omega
  have hNr := size_le_self o.r
  have hNm := size_le_self o.ent.length
  have hNN : Nat.size (nH o) ≤ Nat.size o.ent.length + Nat.size o.r := size_mul_le _ _
  have hNt := size_le_self t
  have hNS := size_le_self o.size
  generalize hX : o.size + t + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2 = X
  have hX2 : 2 ≤ X := by omega
  have hSX : o.size ≤ X := by omega
  have hXW : X ≤ X ^ 2 := Nat.le_self_pow two_ne_zero X
  have h4W : 4 ≤ X ^ 2 := by
    have := Nat.pow_le_pow_left hX2 2
    norm_num at this
    exact this
  have hss : sumSz o.size (2 * o.size) ≤ 8 * X ^ 2 := by
    unfold sumSz
    have : o.size * (2 * o.size) ≤ 2 * X ^ 2 :=
      calc o.size * (2 * o.size) ≤ X * (2 * X) := Nat.mul_le_mul hSX (by omega)
        _ = 2 * X ^ 2 := by ring
    omega
  generalize sumSz o.size (2 * o.size) = s at hct hcv hss
  have hMb : M ≤ 130000 * X ^ 2 := by omega
  have hM2 : M ^ 2 ≤ 16900000000 * X ^ 4 :=
    calc M ^ 2 ≤ (130000 * X ^ 2) ^ 2 := Nat.pow_le_pow_left hMb 2
      _ = 16900000000 * X ^ 4 := by ring
  have hq1 : (2 * o.size + 1) ^ 2 ≤ 9 * X ^ 4 :=
    calc (2 * o.size + 1) ^ 2 ≤ (3 * X ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * X ^ 4 := by ring
  have hq2 : (2 * s + 1) ^ 2 ≤ 289 * X ^ 4 :=
    calc (2 * s + 1) ^ 2 ≤ (17 * X ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 289 * X ^ 4 := by ring
  have hq3 : (4 * s + 105) ^ 2 ≤ 3481 * X ^ 4 :=
    calc (4 * s + 105) ^ 2 ≤ (59 * X ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 3481 * X ^ 4 := by ring
  have h24 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h46 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hprod : o.size * ((o.size + (2 * o.size + 1) ^ 2) + (2 * s + 1) ^ 2) ≤
      X ^ 2 * (299 * X ^ 4) := Nat.mul_le_mul (by omega) (by omega)
  have h6 : X ^ 2 * (299 * X ^ 4) = 299 * X ^ 6 := by ring
  have hs6 : s + 2 ≤ X ^ 6 := by
    have h16 : 16 ≤ X ^ 4 := by
      have := Nat.pow_le_pow_left hX2 4
      norm_num at this
      exact this
    have h1 : 16 * X ^ 2 ≤ X ^ 4 * X ^ 2 := Nat.mul_le_mul h16 le_rfl
    have e6 : X ^ 4 * X ^ 2 = X ^ 6 := by ring
    omega
  have hsC : (s + 2) ^ C0 ≤ X ^ (6 * C0) :=
    calc (s + 2) ^ C0 ≤ (X ^ 6) ^ C0 := Nat.pow_le_pow_left hs6 C0
      _ = X ^ (6 * C0) := by rw [← pow_mul]
  have hA : X ^ 6 ≤ X ^ (6 * C0 + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : X ^ (6 * C0) ≤ X ^ (6 * C0 + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have h41 : 2199023255552 ≤ X ^ 41 := by
    have := Nat.pow_le_pow_left hX2 41
    norm_num at this
    exact this
  have hfin : X ^ 41 * X ^ (6 * C0 + 6) = X ^ (6 * C0 + 47) := by
    rw [← pow_add]; congr 1; omega
  have hmul : 2199023255552 * X ^ (6 * C0 + 6) ≤ X ^ 41 * X ^ (6 * C0 + 6) :=
    Nat.mul_le_mul h41 le_rfl
  omega

end Main

end CritFPTAS.LOPerc.N
