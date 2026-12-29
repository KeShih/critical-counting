import CritFPTAS.LOPercLemmas

/-!
# loperc node M2e `outRepAtM_time_le` (time of the extraction mirror)

Frozen statement: `LOPercNodes.lean:647` (`CritFPTAS.LOPerc.outRepAtM_time_le`, v1 sub-node M2e of
M2; frozen copies `frozen/loperc/LOPercNodes.lean` and
`formalization/frozen-snapshots/loperc/LOPercNodes.lean`, sha256
`d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`); design report
`formalization/reports/LOPERC-design.md` §12–§13 and the round-1 entry for M2e.

**Status: [PROVED] from the two `may_assume` nodes**, M1h `outRepAtM_val` and S3a
`extract_bits`, taken as explicit hypotheses whose types are verbatim the frozen statements:
`H_outRepAtM_val` with its section variables `{V} [DecidableEq V] {d}` quantified (M1 convention, it
is needed at every `V`), `H_extract_bits` at the same `d` (its own `hK_*` binders as arrows).  The
six K-LA interface hypotheses `hK_*` are those of the frozen statement itself, verbatim.  No other
hypothesis; no source input.  Only the value conjuncts (i)–(vi) of M1h are used (not the last one,
the value of `outRepAtM` itself), and of S3a all seven bit bounds.

Source: learner.md Lemma 9 ("Everything is rational: LDLᵀ, `Ĝ^{-1}` by T1, and only the brackets of
T4"), Lemma 10 (certificates); COMPUTABLE-SIMPLIFIED §3 Step 4 (`lmoPercM_time_le`).

## Proof

`outRepAtM` is a chain of thirteen binds and a `pure`: `hoPtM`, `facsM`, `zcM`, the tables of `Ẑ_j(q)`
and `Z_t(q)` (`zvecM`), of `Y_{j,a}` (`yvecM`), of `P_j` (`pmatM`), `w`, `‖w‖²`, `sqrtHiM`, `v`,
`uvecM`, the certified entries (`mapL` of `readF`, `mEntM`, `certEntM`).  Each bind is split by
`oRT_bind_eq_le` at its known intermediate value (M1h, `facsM_val`, `ghatM_val`, `invQM_val`,
`sqrtHiM_val`, `tabM_val`), never by unfolding the whole mirror.

* **Common bounds.**  `X = size o + t + s + 2`, `Z = X⁴` bounds `t + 1`, `r + 1`, `|ent|`, `N = |ent|·r`,
  the width `W = (t+1)(N + r + 1)`, `size o + 2`, every parameter size and every entry size of `H_f`
  (`oRT_Ctx`).  One exponent `E = C₀ + … + C₆ + 1` dominates S3a and the six K-LA exponents
  (`oRT_K`).  From these: the sizes `sHo` (entries of `H°`), `sSym` (of `sym H°_j`), `bL` (K-LA
  `ldlQ_bits` on `sym H°_j`), `sSq` (pivot brackets, `sizeQ_sqrtLo_le`), `b0 = Z^E` (S3a: `facs`,
  `zvec σ`, `zvec 0`, `ghat`, `pmat`, `mEnt`, `wvec`), `bI` (K-LA `invQ_bits` on `Ĝ_j`), `sN2`
  (`‖w‖²`, clearing denominators), `sNw` (`sqrtHi`); `S` is their sum, so every rational handed to a
  priced primitive has size `≤ S`, every primitive costs `≤ Q = (2S+1)² + 2Z + 2` (index reads and
  index comparisons cost `≤ 2Z + 2`), and every K-LA routine call (`ldlQM`, `sqrtLoRelM`, `invQM`,
  `contrCertOfLDLM`, `sqrtHiM`) costs `≤ H = (Z + S + 2)^E`.
* **Pieces** (`oRT_hoPtM` … `oRT_certEntM`): `tabM` layers by `tabM_time_le` (`≤ Z·c + Z + 1`),
  sums by `sumF_time_sz` (summands of size `≤ 2S`), `if`/`dite`/`match` by case split.
  `facQM`: `symQM`, `ldlQM` (`hK_ldlQM_time_le`), on `.psd L D` the brackets (`hK_sqrtM_time_le`
  with `D k` bits from `hK_ldlQ_bits`) and the products `s_k L[a,k]`, on `.neg` the zero table.
  `pmatM`: `ghatM` (bits of `Ẑ_j` from S3a), `invQM` (`hK_invQM_time_le`), the products with the
  entries of `Ĝ_j⁻¹` (`hK_invQ_bits` at the S3a bound of `ghat`).  `mEntM`: `readF`, the charged
  `ltN` (key time `≤ size o`), the tables of sums with the bits of `yvec` (`facs` entries or `0`)
  and `pmat` (S3a); `certEntM`: `hK_contrCertOfLDLM_time_le` at the S3a bound of `mEnt`, the
  fallback tables.
* **Total** `oRT_tot E Z`, a fixed polynomial expression in `Z` for fixed `E`; the closure `oRT_P1`
  (`f Z ≤ (Z+2)^K`, pattern of `klakitN_valQM_time_le.P1`) gives `K`, and `(X⁴ + 2)^K ≤ X^{5K}`, so
  `C = 5K`.

**Kernel note.**  The value of the `P_j` table is proved by the propositional rewrite
`oRT_val_readV_bind` (`(readV v i >>= f).val = (f (v i)).val`, `rfl` once in a generic context).  The
first version used `simp only [val_bind, readV_val]`, whose definitional rewrite made the kernel
unfold `pmatM` (deterministic timeout, then > 6 GB); located by bisection (scratch `oRT_bis/`).

Reused (exact names): `CriticalCounting.Walks.Cost.{sumF_time_sz, sumSz, sizeQ_list_sum_le,
sumF_val}`, `CriticalCounting.Walks.Solve.{tabM_time_le, tabM_val, sum_map_le', readM_val,
readV_val}`, `CriticalCounting.Ising.Cost.{sizeQ_mul_le, sizeQ_add_le, sizeQ_sub_le, sizeQ_div_le,
sizeQ_one, sizeQ_zero, size_le_self, eqN_time, ltN_time, mapL_time}`,
`CriticalCounting.Ising.Cost.TimeM.{time_bind, time_charge, val_bind, val_charge}`,
`CritFPTAS.KLA.{readV_time, readM_time, sizeQ_sqrtLo_le, ldlQM_val, invQM_val, sqrtHiM_val,
sqrtLoRelM_val, zeroMatM}`, `CritFPTAS.LOPerc.{symQM_val, facsM_val, ghatM_val}` (LOPercLemmas),
`CritFPTAS.LOT.{sizeQ_core_le, sizeQ_e_le}` (LinOracleTBasic); copied and renamed (originals private
or in parallel node files, not importable): the closure `P1` (`klakitN_valQM_time_le`, as
`stepT_P1` of M2c2), `stepT_bind_le`/`stepT_tabM_le`/`stepT_sizeQ_sqrtLoRel_le` (M2c2),
`lmoT_keyTime_le` (M2), `exB_vmat_le`/`exB_hsPt_le`/`exB_finsum` (S3a).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM readM_val readV_val tabM_val)
open CriticalCounting.Walks.Cost (sumF sumF_val sumSz sumF_time_sz sizeQ_sumF_le)

/-! ## 1. A one-variable polynomial closure (pattern of `klakitN_valQM_time_le.P1`) -/

/-- `f Z` is at most a fixed power of `Z + 2`. -/
private def oRT_P1 (f : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ Z, f Z ≤ (Z + 2) ^ K

private theorem oRT_P1.const (c : ℕ) : oRT_P1 (fun _ => c) :=
  ⟨c, fun _ => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem oRT_P1.var : oRT_P1 (fun Z => Z) :=
  ⟨1, fun Z => by show Z ≤ _; rw [pow_one]; omega⟩

private theorem oRT_P1.add {f g : ℕ → ℕ} (hf : oRT_P1 f) (hg : oRT_P1 g) :
    oRT_P1 (fun Z => f Z + g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun Z => ?_⟩
  show f Z + g Z ≤ _
  have hX : 1 ≤ Z + 2 := by omega
  have h1 : (Z + 2) ^ a ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (Z + 2) ^ b ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (Z + 2) ^ (a + b) * 2 ≤ (Z + 2) ^ (a + b) * (Z + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha Z
  have := hb Z
  omega

private theorem oRT_P1.mul {f g : ℕ → ℕ} (hf : oRT_P1 f) (hg : oRT_P1 g) :
    oRT_P1 (fun Z => f Z * g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun Z => by rw [pow_add]; exact Nat.mul_le_mul (ha Z) (hb Z)⟩

private theorem oRT_P1.pow {f : ℕ → ℕ} (hf : oRT_P1 f) (k : ℕ) :
    oRT_P1 (fun Z => f Z ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun Z => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha Z) k⟩

private theorem oRT_P1.size {f : ℕ → ℕ} (hf : oRT_P1 f) :
    oRT_P1 (fun Z => Nat.size (f Z)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun Z => (size_le_self _).trans (ha Z)⟩

/-! ## 2. The explicit bounds, as functions of the common bound `Z` (and one exponent `E`) -/

/-- One `tabM` layer of length `≤ Z` whose cells cost `≤ c`. -/
private def oRT_t1 (Z c : ℕ) : ℕ := Z * c + Z + 1
/-- Entries of `H°` (and of the intermediate products of `hoPtM`). -/
private def oRT_sHo (Z : ℕ) : ℕ := 10 * Z + 17
/-- Entries of `sym(H°_j)`. -/
private def oRT_sSym (Z : ℕ) : ℕ := 4 * oRT_sHo Z + 4
/-- Entries of the `ldlQ` factors of `sym(H°_j)` (K-LA `ldlQ_bits`). -/
private def oRT_bL (E Z : ℕ) : ℕ := (Z + oRT_sSym Z + 2) ^ E
/-- The pivot brackets `sqrtLoRel (D k) τ`. -/
private def oRT_sSq (E Z : ℕ) : ℕ :=
  oRT_bL E Z + 3 * ((Z + 3 + oRT_bL E Z) + (2 * (oRT_bL E Z + 2) + 1)) + 17
/-- The extraction intermediates (S3a `extract_bits`). -/
private def oRT_b0 (E Z : ℕ) : ℕ := Z ^ E
/-- Entries of `Ĝ_j⁻¹` (K-LA `invQ_bits`). -/
private def oRT_bI (E Z : ℕ) : ℕ := (Z + oRT_b0 E Z + 2) ^ E
/-- `‖w‖²`. -/
private def oRT_sN2 (E Z : ℕ) : ℕ := sumSz Z (2 * oRT_b0 E Z)
/-- `sqrtHi ‖w‖² τa`. -/
private def oRT_sNw (E Z : ℕ) : ℕ := 2 * ((oRT_sN2 E Z + 3 * Z + 17) + Z) + 1
/-- A common bound for the size of every rational handed to a priced primitive. -/
private def oRT_S (E Z : ℕ) : ℕ := Z + oRT_sHo Z + oRT_sSym Z + oRT_bL E Z + oRT_sSq E Z +
  oRT_b0 E Z + oRT_bI E Z + oRT_sN2 E Z + oRT_sNw E Z
/-- A common bound for the price of one primitive (rational operation on sizes `≤ S`, index read,
index comparison). -/
private def oRT_Q (E Z : ℕ) : ℕ := (2 * oRT_S E Z + 1) ^ 2 + 2 * Z + 2
/-- A common bound for one K-LA routine call. -/
private def oRT_H (E Z : ℕ) : ℕ := (Z + oRT_S E Z + 2) ^ E
/-- A `sumF` of length `≤ Z` whose summands cost `≤ c` and have size `≤ 2S` (`sumF_time_sz`). -/
private def oRT_SF (E Z c : ℕ) : ℕ := Z * (c + (2 * sumSz Z (2 * oRT_S E Z) + 1) ^ 2)

private def oRT_bHo (E Z : ℕ) : ℕ :=
  oRT_Q E Z + oRT_t1 Z (oRT_t1 Z (oRT_t1 Z (7 * oRT_Q E Z)))
private def oRT_bFac (E Z : ℕ) : ℕ :=
  oRT_t1 Z (oRT_t1 Z (4 * oRT_Q E Z)) + (oRT_H E Z +
    (oRT_t1 Z (oRT_Q E Z + oRT_H E Z) + oRT_t1 Z (oRT_t1 Z (3 * oRT_Q E Z))))
private def oRT_bFs (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_Q E Z + oRT_bFac E Z)
private def oRT_bZc (E Z : ℕ) : ℕ :=
  oRT_t1 Z (oRT_t1 Z (oRT_t1 Z (oRT_SF E Z (5 * oRT_Q E Z))))
private def oRT_bZh (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_t1 Z (oRT_t1 Z (5 * oRT_Q E Z)))
private def oRT_bZ0 (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_t1 Z (5 * oRT_Q E Z))
private def oRT_bYv (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_t1 Z (oRT_t1 Z (3 * oRT_Q E Z)))
private def oRT_bPmat (E Z : ℕ) : ℕ :=
  oRT_t1 Z (oRT_t1 Z (oRT_SF E Z (5 * oRT_Q E Z))) +
    (oRT_H E Z + oRT_t1 Z (oRT_t1 Z (oRT_SF E Z (4 * oRT_Q E Z))))
private def oRT_bPm (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_Q E Z + oRT_bPmat E Z)
private def oRT_bW (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_SF E Z (4 * oRT_Q E Z))
private def oRT_bN2 (E Z : ℕ) : ℕ := oRT_SF E Z (2 * oRT_Q E Z)
private def oRT_bV (E Z : ℕ) : ℕ := oRT_t1 Z (2 * oRT_Q E Z)
private def oRT_bU (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_Q E Z)
private def oRT_bME (E Z : ℕ) : ℕ :=
  oRT_Q E Z + (oRT_Q E Z + oRT_t1 Z (oRT_t1 Z (oRT_SF E Z (7 * oRT_Q E Z))))
private def oRT_bCE (E Z : ℕ) : ℕ :=
  oRT_H E Z + (oRT_t1 Z (oRT_t1 Z 0) + (oRT_t1 Z (oRT_t1 Z (oRT_Q E Z)) + (oRT_t1 Z 0 + 0)))
private def oRT_bEs (E Z : ℕ) : ℕ := oRT_t1 Z (oRT_Q E Z + (oRT_bME E Z + oRT_bCE E Z))
/-- **The total**, in the order of the binds of `outRepAtM`. -/
private def oRT_tot (E Z : ℕ) : ℕ :=
  oRT_bHo E Z + (oRT_bFs E Z + (oRT_bZc E Z + (oRT_bZh E Z + (oRT_bZ0 E Z + (oRT_bYv E Z +
    (oRT_bPm E Z + (oRT_bW E Z + (oRT_bN2 E Z + (oRT_H E Z + (oRT_bV E Z + (oRT_bU E Z +
      (oRT_bEs E Z + 0))))))))))))

/-! ### Polynomiality of the bounds -/

private theorem oRT_P1.t1 {f : ℕ → ℕ} (hf : oRT_P1 f) : oRT_P1 (fun Z => oRT_t1 Z (f Z)) := by
  unfold oRT_t1
  exact ((oRT_P1.var.mul hf).add oRT_P1.var).add (oRT_P1.const 1)

private theorem oRT_P1_S (E : ℕ) : oRT_P1 (fun Z => oRT_S E Z) := by
  unfold oRT_S oRT_sNw oRT_sN2 oRT_bI oRT_b0 oRT_sSq oRT_bL oRT_sSym oRT_sHo sumSz
  repeat' (first
    | with_reducible exact oRT_P1.var
    | with_reducible apply oRT_P1.add
    | with_reducible apply oRT_P1.mul
    | with_reducible apply oRT_P1.pow
    | with_reducible apply oRT_P1.size
    | with_reducible apply oRT_P1.const)

private theorem oRT_P1_Q (E : ℕ) : oRT_P1 (fun Z => oRT_Q E Z) := by
  unfold oRT_Q
  have hS := oRT_P1_S E
  repeat' (first
    | with_reducible exact oRT_P1.var
    | with_reducible exact hS
    | with_reducible apply oRT_P1.add
    | with_reducible apply oRT_P1.mul
    | with_reducible apply oRT_P1.pow
    | with_reducible apply oRT_P1.const)

private theorem oRT_P1_H (E : ℕ) : oRT_P1 (fun Z => oRT_H E Z) := by
  unfold oRT_H
  have hS := oRT_P1_S E
  repeat' (first
    | with_reducible exact oRT_P1.var
    | with_reducible exact hS
    | with_reducible apply oRT_P1.add
    | with_reducible apply oRT_P1.pow
    | with_reducible apply oRT_P1.const)

private theorem oRT_P1.SF (E : ℕ) {f : ℕ → ℕ} (hf : oRT_P1 f) :
    oRT_P1 (fun Z => oRT_SF E Z (f Z)) := by
  unfold oRT_SF sumSz
  have hS := oRT_P1_S E
  repeat' (first
    | with_reducible exact oRT_P1.var
    | with_reducible exact hS
    | with_reducible exact hf
    | with_reducible apply oRT_P1.add
    | with_reducible apply oRT_P1.mul
    | with_reducible apply oRT_P1.pow
    | with_reducible apply oRT_P1.size
    | with_reducible apply oRT_P1.const)

private theorem oRT_P1_tot (E : ℕ) : oRT_P1 (fun Z => oRT_tot E Z) := by
  unfold oRT_tot oRT_bHo oRT_bFs oRT_bFac oRT_bZc oRT_bZh oRT_bZ0 oRT_bYv oRT_bPm oRT_bPmat oRT_bW
    oRT_bN2 oRT_bV oRT_bU oRT_bEs oRT_bME oRT_bCE
  have hQ := oRT_P1_Q E
  have hH := oRT_P1_H E
  repeat' (first
    | with_reducible exact oRT_P1.var
    | with_reducible exact hQ
    | with_reducible exact hH
    | with_reducible apply oRT_P1.t1
    | with_reducible apply oRT_P1.SF
    | with_reducible apply oRT_P1.add
    | with_reducible apply oRT_P1.mul
    | with_reducible apply oRT_P1.const)

/-! ### Elementary comparisons -/

private theorem oRT_Z_le_S (E Z : ℕ) : Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_sHo_le_S (E Z : ℕ) : oRT_sHo Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_sSym_le_S (E Z : ℕ) : oRT_sSym Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_bL_le_S (E Z : ℕ) : oRT_bL E Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_sSq_le_S (E Z : ℕ) : oRT_sSq E Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_b0_le_S (E Z : ℕ) : oRT_b0 E Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_bI_le_S (E Z : ℕ) : oRT_bI E Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_sN2_le_S (E Z : ℕ) : oRT_sN2 E Z ≤ oRT_S E Z := by unfold oRT_S; omega
private theorem oRT_sNw_le_S (E Z : ℕ) : oRT_sNw E Z ≤ oRT_S E Z := by unfold oRT_S; omega

private theorem oRT_op_le {E Z x y : ℕ} (hx : x ≤ oRT_S E Z) (hy : y ≤ oRT_S E Z) :
    (x + y + 1) ^ 2 ≤ oRT_Q E Z := by
  unfold oRT_Q
  have : x + y + 1 ≤ 2 * oRT_S E Z + 1 := by omega
  have := Nat.pow_le_pow_left this 2
  omega

private theorem oRT_idx_le {E Z i : ℕ} (h : i ≤ 2 * Z + 2) : i ≤ oRT_Q E Z := by
  unfold oRT_Q; omega

private theorem oRT_H_le {E Z n s : ℕ} (hn : n ≤ Z) (hs : s ≤ oRT_S E Z) :
    (n + s + 2) ^ E ≤ oRT_H E Z :=
  Nat.pow_le_pow_left (by omega) E

private theorem oRT_H_le' {E Z s : ℕ} (hs : s ≤ oRT_S E Z) : (s + 2) ^ E ≤ oRT_H E Z :=
  Nat.pow_le_pow_left (by omega) E

private theorem oRT_t1_mono {Z c c' : ℕ} (h : c ≤ c') : oRT_t1 Z c ≤ oRT_t1 Z c' := by
  unfold oRT_t1; have := Nat.mul_le_mul_left Z h; omega

private theorem oRT_one_le_b0 {E Z : ℕ} (hZ : 1 ≤ Z) : 1 ≤ oRT_b0 E Z := Nat.one_le_pow _ _ hZ

/-! ## 3. Generic pieces -/

/-- Time of a bind, uniformly in the intermediate value. -/
private theorem oRT_bind_le {α β : Type} {m : TimeM α} {f : α → TimeM β} {a b : ℕ}
    (hm : m.time ≤ a) (hf : ∀ x, (f x).time ≤ b) : (m >>= f).time ≤ a + b := by
  rw [time_bind]; exact Nat.add_le_add hm (hf _)

/-- Time of a bind at a known intermediate value. -/
private theorem oRT_bind_eq_le {α β : Type} {m : TimeM α} {f : α → TimeM β} {a b : ℕ} (v : α)
    (hm : m.time ≤ a) (hv : m.val = v) (hf : (f v).time ≤ b) : (m >>= f).time ≤ a + b := by
  rw [time_bind, hv]; exact Nat.add_le_add hm hf

/-- The value of a read followed by a continuation, as a propositional rewrite (so that the kernel
never has to unfold the continuation; cf. the M1e kernel-timeout warning). -/
private theorem oRT_val_readV_bind {α β : Type} {n : ℕ} (v : Fin n → α) (i : Fin n)
    (f : α → TimeM β) : (readV v i >>= f).val = (f (v i)).val := rfl

private theorem oRT_ite_le {α : Type} (b : Bool) (x y : TimeM α) {c : ℕ} (hx : x.time ≤ c)
    (hy : y.time ≤ c) : (if b = true then x else y).time ≤ c := by
  cases b <;> simpa

private theorem oRT_dite_le {α : Type} {p : Prop} [Decidable p] (x : p → TimeM α)
    (y : ¬p → TimeM α) {c : ℕ} (hx : ∀ h, (x h).time ≤ c) (hy : ∀ h, (y h).time ≤ c) :
    (dite p x y).time ≤ c := by
  by_cases h : p
  · rw [dif_pos h]; exact hx h
  · rw [dif_neg h]; exact hy h

/-- `tabM` with the length bounded by `Z`. -/
private theorem oRT_tabM_le {α : Type} {n Z c : ℕ} (f : Fin n → TimeM α) (dflt : α) (hn : n ≤ Z)
    (h : ∀ i, (f i).time ≤ c) : (tabM n f dflt).time ≤ oRT_t1 Z c :=
  (CriticalCounting.Walks.Solve.tabM_time_le n f dflt c h).trans
    (by unfold oRT_t1; have := Nat.mul_le_mul_right c hn; omega)

/-- `sumF` with the length bounded by `Z` and summands of size `≤ 2S` (`sumF_time_sz`). -/
private theorem oRT_sumF_le {s : ℕ} (f : Fin s → TimeM ℚ) {E Z c : ℕ} (hN : s ≤ Z)
    (hc : ∀ i, (f i).time ≤ c) (hs : ∀ i, sizeQ (f i).val ≤ 2 * oRT_S E Z) :
    (sumF f).time ≤ oRT_SF E Z c :=
  sumF_time_sz f hN hc hs

private theorem oRT_zeroMatM_le {n Z : ℕ} (hn : n ≤ Z) :
    (zeroMatM n).time ≤ oRT_t1 Z (oRT_t1 Z 0) := by
  unfold zeroMatM
  exact oRT_tabM_le _ _ hn (fun _ => oRT_tabM_le _ _ hn (fun _ => by simp))

private theorem oRT_sizeQ_two : sizeQ (2 : ℚ) = 3 := by decide

section Gen

variable {V : Type} [DecidableEq V] {d : ℕ}

private theorem oRT_r_le_size (o : ObjRepT V d) : o.r ≤ o.size := by unfold ObjRepT.size; omega

private theorem oRT_len_le_size (o : ObjRepT V d) : o.ent.length ≤ o.size := by
  unfold ObjRepT.size; omega

/-- The time of an entry's key is at most the objective size (as `lmoT_keyTime_le` of M2). -/
private theorem oRT_keyTime_le (o : ObjRepT V d) (i : Fin o.ent.length) :
    (o.ent.get i).1.1 ≤ o.size := by
  have h3 : (o.ent.get i).1.size + ∑ p', ∑ q', sizeQ ((o.ent.get i).2 p' q') ≤
      (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ _))
  have h4 : (o.ent.get i).1.1 ≤ (o.ent.get i).1.size := by unfold TKey.size; omega
  unfold ObjRepT.size; omega

/-- Entries of the stacked cores (as `exB_vmat_le` of S3a). -/
private theorem oRT_vmat_le (o : ObjRepT V d) (j : ℕ) (p : Fin o.r) (a : Fin (nH o)) :
    sizeQ (vmat o j p a) ≤ o.size + 1 := by
  show sizeQ (if (o.ent.get a.divNat).1.1 = j then (o.ent.get a.divNat).2 p a.modNat else 0) ≤ _
  split_ifs
  · have := LOT.sizeQ_core_le o a.divNat p a.modNat; omega
  · rw [sizeQ_zero]; omega

/-- Entries of the start point `H^s` (as `exB_hsPt_le` of S3a). -/
private theorem oRT_hsPt_le (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (j : Fin t) (a b : Fin (nH o)) :
    sizeQ (hsPt o t ε j a b) ≤ sizeQ ε + 3 := by
  show sizeQ (if (a : ℕ) = b then ε / 2 else 0) ≤ _
  split_ifs
  · have := sizeQ_div_le ε 2; rw [oRT_sizeQ_two] at this; omega
  · rw [sizeQ_zero]; omega

/-- Entries of the mixed point `H°`. -/
private theorem oRT_hoPt_le (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) {Z : ℕ}
    (hlam : sizeQ P.lam ≤ Z) (hε : sizeQ P.ε ≤ Z) (hH : ∀ j a b, sizeQ (Hf j a b) ≤ Z)
    (j : Fin t) (a b : Fin (nH o)) : sizeQ (hoPt o t P Hf j a b) ≤ oRT_sHo Z := by
  show sizeQ ((1 - P.lam) * Hf j a b + P.lam * hsPt o t P.ε j a b) ≤ _
  have h1 := sizeQ_sub_le 1 P.lam
  rw [sizeQ_one] at h1
  have h2 := sizeQ_mul_le (1 - P.lam) (Hf j a b)
  have h3 := sizeQ_mul_le P.lam (hsPt o t P.ε j a b)
  have h4 := sizeQ_add_le ((1 - P.lam) * Hf j a b) (P.lam * hsPt o t P.ε j a b)
  have h5 := oRT_hsPt_le o t P.ε j a b
  have h6 := hH j a b
  unfold oRT_sHo
  omega

/-- Entries of `sym(H)`. -/
private theorem oRT_symQ_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) {B : ℕ}
    (hH : ∀ a b, sizeQ (H a b) ≤ B) (a b : Fin n) : sizeQ (symQ H a b) ≤ 4 * B + 4 := by
  show sizeQ ((H a b + H b a) / 2) ≤ _
  have h1 := sizeQ_div_le (H a b + H b a) 2
  rw [oRT_sizeQ_two] at h1
  have h2 := sizeQ_add_le (H a b) (H b a)
  have := hH a b
  have := hH b a
  omega

/-- Bits of the relative lower bracket (as `stepT_sizeQ_sqrtLoRel_le` of M2c2, general `τ`). -/
private theorem oRT_sqrtLoRel_le (x τ : ℚ) {B Z : ℕ} (hx : sizeQ x ≤ B) (hτ : sizeQ τ ≤ Z) :
    sizeQ (sqrtLoRel x τ) ≤ B + 3 * ((Z + 3 + B) + (2 * (B + 2) + 1)) + 17 := by
  have e : sqrtLoRel x τ = sqrtLo x (τ / 2 * x / (x + 1)) := rfl
  rw [e]
  have h1 := sizeQ_sqrtLo_le x (τ / 2 * x / (x + 1))
  have h2 := sizeQ_div_le (τ / 2 * x) (x + 1)
  have h3 := sizeQ_mul_le (τ / 2) x
  have h4 := sizeQ_add_le x 1
  rw [sizeQ_one] at h4
  have h5 := sizeQ_div_le τ 2
  rw [oRT_sizeQ_two] at h5
  have h6 : sizeQ (τ / 2 * x / (x + 1)) ≤ (Z + 3 + B) + (2 * (B + 2) + 1) := by omega
  have h7 := Nat.mul_le_mul_left 3 h6
  omega

/-- Bits of the upper bracket `sqrtHi x τ = sqrtLo x τ + τ`. -/
private theorem oRT_sqrtHi_le (x τ : ℚ) {B Z : ℕ} (hx : sizeQ x ≤ B) (hτ : sizeQ τ ≤ Z) :
    sizeQ (sqrtHi x τ) ≤ 2 * ((B + 3 * Z + 17) + Z) + 1 := by
  have e : sqrtHi x τ = sqrtLo x τ + τ := rfl
  rw [e]
  have h1 := sizeQ_sqrtLo_le x τ
  have h2 := sizeQ_add_le (sqrtLo x τ) τ
  omega

/-- Clearing denominators for a `Finset` sum over `Fin n` (as `exB_finsum` of S3a). -/
private theorem oRT_finsum_le {n Nb S : ℕ} (g : Fin n → ℚ) (hg : ∀ i, sizeQ (g i) ≤ S)
    (hn : n ≤ Nb) : sizeQ (∑ i, g i) ≤ sumSz Nb S := by
  rw [← List.sum_ofFn]
  refine CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (fun x hx => ?_) (by simpa using hn)
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hx
  exact hg p

/-- Entries of the images `Y_{j,a}`. -/
private theorem oRT_yvec_le (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    {B : ℕ} (hB : 1 ≤ B) (hF : ∀ j k a, sizeQ (F j k a) ≤ B) (j : Fin t) (a : Fin (nH o))
    (α : Fin (wdt o t)) : sizeQ (yvec o t F j a α) ≤ B := by
  unfold yvec
  split_ifs
  · split
    · exact hF _ _ _
    · rw [sizeQ_zero]; exact hB
  · rw [sizeQ_zero]; exact hB

end Gen

/-! ## 4. The context: uniform K-LA bounds and the size facts of one call -/

/-- The six K-LA interface bounds, with one common exponent `E`. -/
private structure oRT_K (E : ℕ) : Prop where
  lb : ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
    (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ E)
  lt : ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
    (ldlQM n S).time ≤ (n + s + 2) ^ E
  ib : ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
    ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ E
  it : ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
    (invQM n A).time ≤ (n + s + 2) ^ E
  ct : ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
    (contrCertOfLDLM A).time ≤ (r + s + 2) ^ E
  sq : ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
    (sqrtHiM x τ).time ≤ (s + 2) ^ E ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ E

section Ctx

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The size facts of one call, for the common bound `Z` (S3a at exponent `E`). -/
private structure oRT_Ctx (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) (E Z : ℕ) : Prop where
  ht : t + 1 ≤ Z
  hr : o.r + 1 ≤ Z
  hm : o.ent.length ≤ Z
  hN : nH o ≤ Z
  hW : wdt o t ≤ Z
  ho : o.size + 2 ≤ Z
  hlam : sizeQ P.lam ≤ Z
  hε : sizeQ P.ε ≤ Z
  hτ : sizeQ P.τ ≤ Z
  hτa : sizeQ P.τa ≤ Z
  hHf : ∀ j a b, sizeQ (Hf j a b) ≤ Z
  bF : ∀ j k a, sizeQ (facs o t P Hf j k a) ≤ oRT_b0 E Z
  bZ : ∀ j q α, sizeQ (zvec o t P.σ (facs o t P Hf) j q α) ≤ oRT_b0 E Z
  bZ0 : ∀ j q α, sizeQ (zvec o t 0 (facs o t P Hf) j q α) ≤ oRT_b0 E Z
  bG : ∀ j q q', sizeQ (ghat o t P.σ (facs o t P Hf) j q q') ≤ oRT_b0 E Z
  bP : ∀ j q β, sizeQ (pmat o t P.σ (facs o t P Hf) j q β) ≤ oRT_b0 E Z
  bM : ∀ i α β, sizeQ (mEnt o t P.σ (facs o t P Hf) i α β) ≤ oRT_b0 E Z
  bw : ∀ α, sizeQ (wvec o t (facs o t P Hf) α) ≤ oRT_b0 E Z

end Ctx

/-! ## 5. The pieces of `outRepAtM` -/

section Pieces

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **`hoPtM`**: one `subQ`, then three `tabM` of seven primitives. -/
private theorem oRT_hoPtM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) {E Z : ℕ}
    (hc : oRT_Ctx o t P Hf E Z) :
    (hoPtM o t P (hsPt o t P.ε) Hf).time ≤ oRT_bHo E Z := by
  have hS := oRT_Z_le_S E Z
  have hSo := oRT_sHo_le_S E Z
  unfold oRT_sHo at hSo
  have hlam := hc.hlam
  have hε := hc.hε
  unfold hoPtM oRT_bHo
  refine oRT_bind_eq_le (1 - P.lam) ?_ rfl ?_
  · rw [subQ, time_charge]
    exact oRT_op_le (by rw [sizeQ_one]; omega) (by omega)
  · refine oRT_tabM_le _ _ (by have := hc.ht; omega) (fun j => ?_)
    refine oRT_tabM_le _ _ hc.hN (fun a => ?_)
    refine oRT_tabM_le _ _ hc.hN (fun b => ?_)
    simp only [time_bind, readV_time, readM_time, readV_val, readM_val, mulQ, addQ, time_charge,
      val_charge]
    have hl1 : sizeQ (1 - P.lam) ≤ 2 * Z + 5 := by
      have := sizeQ_sub_le 1 P.lam; rw [sizeQ_one] at this; omega
    have hx := hc.hHf j a b
    have hy := oRT_hsPt_le o t P.ε j a b
    have hu := sizeQ_mul_le (1 - P.lam) (Hf j a b)
    have hw := sizeQ_mul_le P.lam (hsPt o t P.ε j a b)
    have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (1 - P.lam)) (y := sizeQ (Hf j a b))
      (by omega) (by omega)
    have e2 := oRT_op_le (E := E) (Z := Z) (x := sizeQ P.lam) (y := sizeQ (hsPt o t P.ε j a b))
      (by omega) (by omega)
    have e3 := oRT_op_le (E := E) (Z := Z) (x := sizeQ ((1 - P.lam) * Hf j a b))
      (y := sizeQ (P.lam * hsPt o t P.ε j a b)) (by omega) (by omega)
    have i1 := oRT_idx_le (E := E) (Z := Z) (i := j.val + 1)
      (by have := j.isLt; have := hc.ht; omega)
    have i2 := oRT_idx_le (E := E) (Z := Z) (i := a.val + b.val + 2)
      (by have := a.isLt; have := b.isLt; have := hc.hN; omega)
    omega

/-- **`symQM`**: two `tabM` of four primitives. -/
private theorem oRT_symQM {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) {E Z : ℕ} (hn : n ≤ Z)
    (hH : ∀ a b, sizeQ (H a b) ≤ oRT_sHo Z) :
    (symQM H).time ≤ oRT_t1 Z (oRT_t1 Z (4 * oRT_Q E Z)) := by
  have hSo := oRT_sHo_le_S E Z
  have hSy := oRT_sSym_le_S E Z
  unfold oRT_sSym at hSy
  unfold symQM
  refine oRT_tabM_le _ _ hn (fun a => ?_)
  refine oRT_tabM_le _ _ hn (fun b => ?_)
  simp only [time_bind, readM_time, readM_val, addQ, divQ, time_charge, val_charge]
  have h1 := hH a b
  have h2 := hH b a
  have h3 := sizeQ_add_le (H a b) (H b a)
  have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (H a b)) (y := sizeQ (H b a))
    (by omega) (by omega)
  have e2 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (H a b + H b a)) (y := sizeQ (2 : ℚ))
    (by omega) (by rw [oRT_sizeQ_two]; have := oRT_Z_le_S E Z; unfold oRT_sHo at hSo; omega)
  have i1 := oRT_idx_le (E := E) (Z := Z) (i := a.val + b.val + 2)
    (by have := a.isLt; have := b.isLt; omega)
  have i2 := oRT_idx_le (E := E) (Z := Z) (i := b.val + a.val + 2)
    (by have := a.isLt; have := b.isLt; omega)
  omega

/-- **`facQM`**: `symQM`, `ldlQM` (K-LA), the brackets (K-LA `sqrtLoRelM`) and the products. -/
private theorem oRT_facQM {n : ℕ} (τ : ℚ) (H : Matrix (Fin n) (Fin n) ℚ) {E Z : ℕ} (hk : oRT_K E)
    (hn : n ≤ Z) (hH : ∀ a b, sizeQ (H a b) ≤ oRT_sHo Z) (hτ : sizeQ τ ≤ Z) :
    (facQM τ H).time ≤ oRT_bFac E Z := by
  have hS := oRT_Z_le_S E Z
  have hLS := oRT_bL_le_S E Z
  have hQS := oRT_sSq_le_S E Z
  unfold facQM oRT_bFac
  refine oRT_bind_eq_le (symQ H) (oRT_symQM H hn hH) (symQM_val H) ?_
  refine oRT_bind_eq_le (ldlQ n (symQ H)) ?_ (ldlQM_val n _) ?_
  · exact (hk.lt n (oRT_sSym Z) (symQ H) (fun a b => oRT_symQ_le H hH a b)).trans
      (oRT_H_le hn (oRT_sSym_le_S E Z))
  have hAll := hk.lb n (oRT_sSym Z) (symQ H) (fun a b => oRT_symQ_le H hH a b)
  generalize ldlQ n (symQ H) = res at hAll ⊢
  cases res with
  | psd L D =>
    obtain ⟨hL, hD⟩ := hAll
    have hL' : ∀ a k, sizeQ (L a k) ≤ oRT_bL E Z := fun a k =>
      (hL a k).trans (Nat.pow_le_pow_left (by omega) E)
    have hD' : ∀ k, sizeQ (D k) ≤ oRT_bL E Z := fun k =>
      (hD k).trans (Nat.pow_le_pow_left (by omega) E)
    dsimp only
    refine oRT_bind_eq_le (fun k => sqrtLoRel (D k) τ) ?_ ?_ ?_
    · refine oRT_tabM_le _ _ hn (fun k => ?_)
      refine oRT_bind_eq_le (D k) ((CritFPTAS.KLA.readV_time D k).le.trans ?_) rfl ?_
      · exact oRT_idx_le (by have := k.isLt; omega)
      · exact (hk.sq (oRT_S E Z) (D k) τ ((hD' k).trans hLS) (by omega)).2.trans
          (oRT_H_le' le_rfl)
    · rw [tabM_val]
      funext k
      simp only [val_bind, readV_val, sqrtLoRelM_val]
    · refine oRT_tabM_le _ _ hn (fun k => ?_)
      refine oRT_tabM_le _ _ hn (fun a => ?_)
      simp only [time_bind, readV_time, readM_time, readV_val, readM_val, mulQ, time_charge]
      have h1 : sizeQ (sqrtLoRel (D k) τ) ≤ oRT_sSq E Z := by
        unfold oRT_sSq; exact oRT_sqrtLoRel_le (D k) τ (hD' k) hτ
      have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (sqrtLoRel (D k) τ)) (y := sizeQ (L a k))
        (by omega) ((hL' a k).trans hLS)
      have i1 := oRT_idx_le (E := E) (Z := Z) (i := k.val + 1) (by have := k.isLt; omega)
      have i2 := oRT_idx_le (E := E) (Z := Z) (i := a.val + k.val + 2)
        (by have := a.isLt; have := k.isLt; omega)
      omega
  | neg x =>
    dsimp only
    refine (oRT_zeroMatM_le hn).trans ?_
    have := oRT_t1_mono (Z := Z) (oRT_t1_mono (Z := Z) (Nat.zero_le (3 * oRT_Q E Z)))
    omega

/-- **`facsM`** at `H°`: one `tabM` over the layers of `readV` and `facQM`. -/
private theorem oRT_facsM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) {E Z : ℕ}
    (hk : oRT_K E) (hc : oRT_Ctx o t P Hf E Z) :
    (facsM o t P (hoPt o t P Hf)).time ≤ oRT_bFs E Z := by
  unfold facsM oRT_bFs
  refine oRT_tabM_le _ _ (by have := hc.ht; omega) (fun j => ?_)
  refine oRT_bind_eq_le (hoPt o t P Hf j) ((CritFPTAS.KLA.readV_time _ j).le.trans ?_) rfl ?_
  · exact oRT_idx_le (by have := j.isLt; have := hc.ht; omega)
  · exact oRT_facQM P.τ _ hk hc.hN (fun a b => oRT_hoPt_le o t P Hf hc.hlam hc.hε hc.hHf j a b) hc.hτ

/-- **`zcM`**: `tabM` over the blocks; block `0` is a zero table, block `j'+1` a table of sums. -/
private theorem oRT_zcM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) {E Z : ℕ}
    (hc : oRT_Ctx o t P Hf E Z) :
    (zcM o t (fun j => vmat o j) (facs o t P Hf)).time ≤ oRT_bZc E Z := by
  have hS := oRT_Z_le_S E Z
  have hb0 := oRT_b0_le_S E Z
  have hr : o.r ≤ Z := by have := hc.hr; omega
  unfold zcM oRT_bZc
  refine oRT_tabM_le _ _ hc.ht (fun j => ?_)
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [Fin.cases_zero]
    refine (oRT_tabM_le _ _ hc.hN (fun _ => oRT_tabM_le (c := 0) _ _ hr (fun _ => by simp))).trans ?_
    exact oRT_t1_mono (oRT_t1_mono (Nat.zero_le _))
  · rw [Fin.cases_succ]
    refine oRT_tabM_le _ _ hc.hN (fun k => ?_)
    refine oRT_tabM_le _ _ hr (fun q => ?_)
    refine oRT_sumF_le _ hc.hN (fun a => ?_) (fun a => ?_)
    · simp only [time_bind, readV_time, readM_time, readV_val, readM_val, mulQ, time_charge]
      have h1 := hc.bF j' k a
      have h2 := oRT_vmat_le o j' q a
      have ho := hc.ho
      have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (facs o t P Hf j' k a))
        (y := sizeQ (vmat o j' q a)) (by omega) (by omega)
      have i1 := oRT_idx_le (E := E) (Z := Z) (i := j'.val + 1)
        (by have := j'.isLt; have := hc.ht; omega)
      have i2 := oRT_idx_le (E := E) (Z := Z) (i := k.val + a.val + 2)
        (by have := k.isLt; have := a.isLt; have := hc.hN; omega)
      have i3 := oRT_idx_le (E := E) (Z := Z) (i := q.val + a.val + 2)
        (by have := q.isLt; have := a.isLt; have := hc.hN; omega)
      omega
    · simp only [val_bind, readV_val, readM_val, mulQ, val_charge]
      have h1 := hc.bF j' k a
      have h2 := oRT_vmat_le o j' q a
      have ho := hc.ho
      have := sizeQ_mul_le (facs o t P Hf j' k a) (vmat o j' q a)
      omega

/-- **`zvecM`**: one `tabM` over `W` of index comparisons and reads (any `s`, any stored `Zc`). -/
private theorem oRT_zvecM (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (Zc : Fin (t + 1) → Fin (nH o) → Fin o.r → ℚ) (j : Fin (t + 1)) (q : Fin o.r) {E Z : ℕ}
    (hW : wdt o t ≤ Z) (ht : t + 1 ≤ Z) (hr : o.r + 1 ≤ Z) (hN : nH o ≤ Z) :
    (zvecM o t s Zc j q).time ≤ oRT_t1 Z (5 * oRT_Q E Z) := by
  have hQ : 2 * Z + 2 ≤ oRT_Q E Z := oRT_idx_le le_rfl
  unfold zvecM
  refine oRT_tabM_le _ _ hW (fun α => ?_)
  have hj := j.isLt
  have hq := q.isLt
  have ha := (finProdFinEquiv.symm α).1.isLt
  have s1 := size_le_self ((finProdFinEquiv.symm α).1.val)
  have s2 := size_le_self j.val
  have s3 := size_le_self q.val
  have s4 := size_le_self o.r
  refine (oRT_bind_le (a := 2 * Z + 1) (b := 8 * Z + 8) ?_
    (fun b => oRT_ite_le _ _ _ ?_ (by simp))).trans (by omega)
  · rw [eqN_time]; unfold sizeN; omega
  · split
    · rename_i k _
      have := k.isLt
      simp only [time_bind, readV_time]
      omega
    · rename_i q' _
      have := q'.isLt
      have s5 := size_le_self q'.val
      refine (oRT_bind_le (a := 2 * Z + 1) (b := 6 * Z + 6) ?_
        (fun e1 => oRT_ite_le _ _ _ (by simp) ?_)).trans (by omega)
      · rw [eqN_time]; unfold sizeN; omega
      refine (oRT_bind_le (a := 2 * Z + 1) (b := 4 * Z + 4) ?_
        (fun e2 => oRT_ite_le _ _ _ ?_ (by simp))).trans (by omega)
      · rw [eqN_time]; unfold sizeN; omega
      refine (oRT_bind_le (a := 2 * Z + 1) (b := Z) ?_
        (fun e3 => oRT_ite_le _ _ _ ?_ (by simp))).trans (by omega)
      · rw [eqN_time]; unfold sizeN; simp; omega
      · rw [readV_time]; omega

/-- **`yvecM`**: one `tabM` over `W` of an index comparison and two reads. -/
private theorem oRT_yvecM (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin t) (a : Fin (nH o)) {E Z : ℕ} (hW : wdt o t ≤ Z) (ht : t + 1 ≤ Z) (hN : nH o ≤ Z) :
    (yvecM o t F j a).time ≤ oRT_t1 Z (3 * oRT_Q E Z) := by
  have hQ : 2 * Z + 2 ≤ oRT_Q E Z := oRT_idx_le le_rfl
  unfold yvecM
  refine oRT_tabM_le _ _ hW (fun α => ?_)
  have hj := j.isLt
  have ha := a.isLt
  have hα := (finProdFinEquiv.symm α).1.isLt
  have s1 := size_le_self ((finProdFinEquiv.symm α).1.val)
  have s2 := size_le_self (j.val + 1)
  refine (oRT_bind_le (a := 2 * Z + 1) (b := 4 * Z + 4) ?_
    (fun b => oRT_ite_le _ _ _ ?_ (by simp))).trans (by omega)
  · rw [eqN_time]; unfold sizeN; omega
  · split
    · rename_i k _
      have := k.isLt
      simp only [time_bind, readV_time, readM_time]
      omega
    · simp

/-- **`uvecM`**: one `tabM` over `W` of one index comparison. -/
private theorem oRT_uvecM (o : ObjRepT V d) (t : ℕ) {E Z : ℕ} (hW : wdt o t ≤ Z) :
    (uvecM o t).time ≤ oRT_bU E Z := by
  have hQ : 2 * Z + 2 ≤ oRT_Q E Z := oRT_idx_le le_rfl
  unfold uvecM oRT_bU
  refine oRT_tabM_le _ _ hW (fun α => ?_)
  have h1 := α.isLt
  have h2 := (uIdx o t).isLt
  have s1 := size_le_self α.val
  have s2 := size_le_self (uIdx o t).val
  refine (oRT_bind_le (a := 2 * Z + 1) (b := 0) ?_
    (fun e => oRT_ite_le _ _ _ (by simp) (by simp))).trans (by omega)
  rw [eqN_time]; unfold sizeN; omega

/-- **`pmatM`** at `Ẑ_j`: `ghatM` (sums over `W`), `invQM` (K-LA), and a table of sums over `r`
with the entries of `Ĝ_j⁻¹` (K-LA `invQ_bits`). -/
private theorem oRT_pmatM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) (j : Fin (t + 1))
    {E Z : ℕ} (hk : oRT_K E) (hc : oRT_Ctx o t P Hf E Z) :
    (pmatM (fun q => zvec o t P.σ (facs o t P Hf) j q)).time ≤ oRT_bPmat E Z := by
  have hS := oRT_Z_le_S E Z
  have hb0 := oRT_b0_le_S E Z
  have hbI := oRT_bI_le_S E Z
  have hr : o.r ≤ Z := by have := hc.hr; omega
  unfold pmatM oRT_bPmat
  refine oRT_bind_eq_le (ghat o t P.σ (facs o t P Hf) j) ?_ (ghatM_val _) ?_
  · unfold ghatM
    refine oRT_tabM_le _ _ hr (fun q => ?_)
    refine oRT_tabM_le _ _ hr (fun q' => ?_)
    refine oRT_sumF_le _ hc.hW (fun α => ?_) (fun α => ?_)
    · simp only [time_bind, readV_time, readV_val, mulQ, time_charge]
      have h1 := hc.bZ j q α
      have h2 := hc.bZ j q' α
      have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (zvec o t P.σ (facs o t P Hf) j q α))
        (y := sizeQ (zvec o t P.σ (facs o t P Hf) j q' α)) (by omega) (by omega)
      have i1 := oRT_idx_le (E := E) (Z := Z) (i := q.val + 1) (by have := q.isLt; omega)
      have i2 := oRT_idx_le (E := E) (Z := Z) (i := q'.val + 1) (by have := q'.isLt; omega)
      have i3 := oRT_idx_le (E := E) (Z := Z) (i := α.val + 1)
        (by have := α.isLt; have := hc.hW; omega)
      omega
    · simp only [val_bind, readV_val, mulQ, val_charge]
      have h1 := hc.bZ j q α
      have h2 := hc.bZ j q' α
      have := sizeQ_mul_le (zvec o t P.σ (facs o t P Hf) j q α) (zvec o t P.σ (facs o t P Hf) j q' α)
      omega
  refine oRT_bind_eq_le (invQ o.r (ghat o t P.σ (facs o t P Hf) j)) ?_ (invQM_val _ _) ?_
  · exact (hk.it o.r (oRT_S E Z) _ (fun a b => (hc.bG j a b).trans hb0)).trans (oRT_H_le hr le_rfl)
  have hI : ∀ a b, sizeQ (invQ o.r (ghat o t P.σ (facs o t P Hf) j) a b) ≤ oRT_bI E Z := fun a b =>
    (hk.ib o.r (oRT_b0 E Z) _ (fun a b => hc.bG j a b) a b).trans (Nat.pow_le_pow_left (by omega) E)
  refine oRT_tabM_le _ _ hr (fun q => ?_)
  refine oRT_tabM_le _ _ hc.hW (fun β => ?_)
  refine oRT_sumF_le _ hr (fun q' => ?_) (fun q' => ?_)
  · simp only [time_bind, readV_time, readM_time, readV_val, readM_val, mulQ, time_charge]
    have h1 := hI q q'
    have h2 := hc.bZ j q' β
    have e1 := oRT_op_le (E := E) (Z := Z)
      (x := sizeQ (invQ o.r (ghat o t P.σ (facs o t P Hf) j) q q'))
      (y := sizeQ (zvec o t P.σ (facs o t P Hf) j q' β)) (by omega) (by omega)
    have i1 := oRT_idx_le (E := E) (Z := Z) (i := q.val + q'.val + 2)
      (by have := q.isLt; have := q'.isLt; omega)
    have i2 := oRT_idx_le (E := E) (Z := Z) (i := q'.val + 1) (by have := q'.isLt; omega)
    have i3 := oRT_idx_le (E := E) (Z := Z) (i := β.val + 1)
      (by have := β.isLt; have := hc.hW; omega)
    omega
  · simp only [val_bind, readV_val, readM_val, mulQ, val_charge]
    have h1 := hI q q'
    have h2 := hc.bZ j q' β
    have := sizeQ_mul_le (invQ o.r (ghat o t P.σ (facs o t P Hf) j) q q')
      (zvec o t P.σ (facs o t P Hf) j q' β)
    omega

/-- **`mEntM`** at the stored `Y` and `P`: `readF`, the charged `ltN`, and two `tabM` over `W` of
sums over `r` (or the zero table). -/
private theorem oRT_mEntM (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
    (i : Fin o.ent.length) {E Z : ℕ} (hc : oRT_Ctx o t P Hf E Z) :
    (mEntM o t (fun j a => yvec o t (facs o t P Hf) j a)
      (fun j => pmat o t P.σ (facs o t P Hf) j) i).time ≤ oRT_bME E Z := by
  have hS := oRT_Z_le_S E Z
  have hb0 := oRT_b0_le_S E Z
  have hr : o.r ≤ Z := by have := hc.hr; omega
  have hb1 : 1 ≤ oRT_b0 E Z := oRT_one_le_b0 (by have := hc.ht; omega)
  unfold mEntM oRT_bME
  refine oRT_bind_eq_le (o.ent.get i) ?_ rfl ?_
  · rw [readF, time_charge]
    exact oRT_idx_le (by have := i.isLt; have := hc.hm; omega)
  erw [Costfix.checkedM_eq]
  refine oRT_bind_le ?_ (fun _ => ?_)
  · rw [ltN_time]
    have h1 := (size_le_self _).trans (oRT_keyTime_le o i)
    have h2 := size_le_self t
    have := hc.ho
    have := hc.ht
    unfold sizeN
    exact oRT_idx_le (by omega)
  refine oRT_dite_le _ _ (fun h => ?_) (fun h => ?_)
  · refine oRT_tabM_le _ _ hc.hW (fun α => ?_)
    refine oRT_tabM_le _ _ hc.hW (fun β => ?_)
    refine oRT_sumF_le _ hr (fun q => ?_) (fun q => ?_)
    · simp only [time_bind, readV_time, readV_val, mulQ, time_charge]
      have h1 := oRT_yvec_le o t (facs o t P Hf) hb1 hc.bF ⟨(o.ent.get i).1.1, h⟩
        (finProdFinEquiv (i, q)) α
      have h2 := hc.bP (Fin.castSucc ⟨(o.ent.get i).1.1, h⟩) q β
      have e1 := oRT_op_le (E := E) (Z := Z)
        (x := sizeQ (yvec o t (facs o t P Hf) ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α))
        (y := sizeQ (pmat o t P.σ (facs o t P Hf) (Fin.castSucc ⟨(o.ent.get i).1.1, h⟩) q β))
        (by omega) (by omega)
      have i1 := (finProdFinEquiv (i, q)).isLt
      have hN' : o.ent.length * o.r ≤ Z := hc.hN
      have := hc.ht
      have := hc.hW
      have := hc.hN
      have := α.isLt
      have := β.isLt
      have := q.isLt
      have i2 := oRT_idx_le (E := E) (Z := Z) (i := 2 * Z + 2) le_rfl
      simp only [Fin.val_castSucc]
      omega
    · simp only [val_bind, readV_val, mulQ, val_charge]
      have h1 := oRT_yvec_le o t (facs o t P Hf) hb1 hc.bF ⟨(o.ent.get i).1.1, h⟩
        (finProdFinEquiv (i, q)) α
      have h2 := hc.bP (Fin.castSucc ⟨(o.ent.get i).1.1, h⟩) q β
      have := sizeQ_mul_le
        (yvec o t (facs o t P Hf) ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α)
        (pmat o t P.σ (facs o t P Hf) (Fin.castSucc ⟨(o.ent.get i).1.1, h⟩) q β)
      omega
  · exact (oRT_zeroMatM_le hc.hW).trans (oRT_t1_mono (oRT_t1_mono (Nat.zero_le _)))

/-- **`certEntM`**: `contrCertOfLDLM` (K-LA) and, on failure, the zero/identity/one tables. -/
private theorem oRT_certEntM {r : ℕ} (κ : TKey V d) (A : Matrix (Fin r) (Fin r) ℚ) {E Z : ℕ}
    (hk : oRT_K E) (hr : r ≤ Z) (hA : ∀ i j, sizeQ (A i j) ≤ oRT_S E Z) :
    (certEntM κ A).time ≤ oRT_bCE E Z := by
  have hQ : 2 * Z + 2 ≤ oRT_Q E Z := oRT_idx_le le_rfl
  unfold certEntM oRT_bCE
  refine oRT_bind_le ((hk.ct r _ A hA).trans (oRT_H_le hr le_rfl)) (fun c => ?_)
  rcases c with _ | ⟨L, D⟩
  · dsimp only
    refine oRT_bind_le (oRT_zeroMatM_le hr) (fun _ => ?_)
    refine oRT_bind_le ?_ (fun _ => ?_)
    · refine oRT_tabM_le _ _ hr (fun a => oRT_tabM_le _ _ hr (fun b => ?_))
      have h1 := a.isLt
      have h2 := b.isLt
      have s1 := size_le_self a.val
      have s2 := size_le_self b.val
      refine (oRT_bind_le (a := 2 * Z + 1) (b := 0) ?_
        (fun e => oRT_ite_le _ _ _ (by simp) (by simp))).trans (by omega)
      rw [eqN_time]; unfold sizeN; omega
    · refine oRT_bind_le (oRT_tabM_le (c := 0) _ _ hr (fun _ => by simp)) (fun _ => by simp)
  · dsimp only
    simp

/-- **The bind chain of `outRepAtM`**, for one call, from the value conjuncts of M1h. -/
private theorem oRT_main (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) {E Z : ℕ}
    (hval : (hoPtM o t P (hsPt o t P.ε) Hf).val = hoPt o t P Hf ∧
      (∀ F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ,
        (zcM o t (fun j => vmat o j) F).val = zcoord o t F) ∧
      (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r),
        (zvecM o t s (zcoord o t F) j q).val = zvec o t s F j q) ∧
      (∀ (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin t) (a : Fin (nH o)),
        (yvecM o t F j a).val = yvec o t F j a) ∧
      (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)),
        (pmatM (fun q => zvec o t s F j q)).val = pmat o t s F j) ∧
      (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length),
        (mEntM o t (fun j a => yvec o t F j a) (fun j => pmat o t s F j) i).val = mEnt o t s F i) ∧
      (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).val = outRepAt o t P Hf)
    (hk : oRT_K E) (hc : oRT_Ctx o t P Hf E Z) :
    (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).time ≤ oRT_tot E Z := by
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, -⟩ := hval
  have hS := oRT_Z_le_S E Z
  have hb0 := oRT_b0_le_S E Z
  have hr : o.r ≤ Z := by have := hc.hr; omega
  have hQ : 2 * Z + 2 ≤ oRT_Q E Z := oRT_idx_le le_rfl
  have hW := hc.hW
  unfold outRepAtM oRT_tot
  -- `H°`
  refine oRT_bind_eq_le (hoPt o t P Hf) (oRT_hoPtM o t P Hf hc) hv1 ?_
  -- the factors
  refine oRT_bind_eq_le (facs o t P Hf) (oRT_facsM o t P Hf hk hc) (facsM_val o t P _) ?_
  -- the `Z` coordinates
  refine oRT_bind_eq_le (zcoord o t (facs o t P Hf)) (oRT_zcM o t P Hf hc) (hv2 _) ?_
  -- `Ẑ_j(q)`
  refine oRT_bind_eq_le (fun j q => zvec o t P.σ (facs o t P Hf) j q) ?_ ?_ ?_
  · unfold oRT_bZh
    exact oRT_tabM_le _ _ hc.ht (fun j => oRT_tabM_le _ _ hr (fun q =>
      oRT_zvecM o t _ _ j q hc.hW hc.ht hc.hr hc.hN))
  · rw [tabM_val]; funext j; rw [tabM_val]; funext q; exact hv3 _ _ j q
  -- `Z_t(q)`
  refine oRT_bind_eq_le (fun q => zvec o t 0 (facs o t P Hf) (Fin.last t) q) ?_ ?_ ?_
  · unfold oRT_bZ0
    exact oRT_tabM_le _ _ hr (fun q => oRT_zvecM o t _ _ _ q hc.hW hc.ht hc.hr hc.hN)
  · rw [tabM_val]; funext q; exact hv3 _ _ _ q
  -- the images `Y_{j,a}`
  refine oRT_bind_eq_le (fun j a => yvec o t (facs o t P Hf) j a) ?_ ?_ ?_
  · unfold oRT_bYv
    exact oRT_tabM_le _ _ (by have := hc.ht; omega) (fun j => oRT_tabM_le _ _ hc.hN (fun a =>
      oRT_yvecM o t _ j a hc.hW hc.ht hc.hN))
  · rw [tabM_val]; funext j; rw [tabM_val]; funext a; exact hv4 _ j a
  -- `P_j`
  refine oRT_bind_eq_le (fun j => pmat o t P.σ (facs o t P Hf) j) ?_ ?_ ?_
  · unfold oRT_bPm
    refine oRT_tabM_le _ _ hc.ht (fun j => ?_)
    refine oRT_bind_eq_le (fun q => zvec o t P.σ (facs o t P Hf) j q) ?_ rfl
      (oRT_pmatM o t P Hf j hk hc)
    exact (CritFPTAS.KLA.readV_time _ j).le.trans
      (oRT_idx_le (by have := j.isLt; have := hc.ht; omega))
  · rw [tabM_val]; funext j; rw [oRT_val_readV_bind]; exact hv5 _ _ j
  -- `w`
  refine oRT_bind_eq_le (wvec o t (facs o t P Hf)) ?_ ?_ ?_
  · unfold oRT_bW
    refine oRT_tabM_le _ _ hc.hW (fun α => ?_)
    refine oRT_sumF_le _ hr (fun p => ?_) (fun p => ?_)
    · simp only [time_bind, readV_time, readV_val, mulQ, time_charge]
      have h1 := LOT.sizeQ_e_le o p
      have h2 := hc.bZ0 (Fin.last t) p α
      have ho := hc.ho
      have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (o.e p))
        (y := sizeQ (zvec o t 0 (facs o t P Hf) (Fin.last t) p α)) (by omega) (by omega)
      have := p.isLt
      have := α.isLt
      omega
    · simp only [val_bind, readV_val, mulQ, val_charge]
      have h1 := LOT.sizeQ_e_le o p
      have h2 := hc.bZ0 (Fin.last t) p α
      have ho := hc.ho
      have := sizeQ_mul_le (o.e p) (zvec o t 0 (facs o t P Hf) (Fin.last t) p α)
      omega
  · rw [tabM_val]; funext α; simp only [sumF_val, val_bind, readV_val, mulQ, val_charge]; rfl
  -- `‖w‖²`
  refine oRT_bind_eq_le (∑ α, wvec o t (facs o t P Hf) α * wvec o t (facs o t P Hf) α) ?_ ?_ ?_
  · unfold oRT_bN2
    refine oRT_sumF_le _ hc.hW (fun α => ?_) (fun α => ?_)
    · simp only [time_bind, readV_time, readV_val, mulQ, time_charge]
      have h1 := hc.bw α
      have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (wvec o t (facs o t P Hf) α))
        (y := sizeQ (wvec o t (facs o t P Hf) α)) (by omega) (by omega)
      have := α.isLt
      omega
    · simp only [val_bind, readV_val, mulQ, val_charge]
      have h1 := hc.bw α
      have := sizeQ_mul_le (wvec o t (facs o t P Hf) α) (wvec o t (facs o t P Hf) α)
      omega
  · simp only [sumF_val, val_bind, readV_val, mulQ, val_charge]
  -- `sqrtHi ‖w‖² τa`
  have hn2 : sizeQ (∑ α, wvec o t (facs o t P Hf) α * wvec o t (facs o t P Hf) α) ≤
      oRT_sN2 E Z := by
    unfold oRT_sN2
    exact oRT_finsum_le _ (fun α => (sizeQ_mul_le _ _).trans (by have := hc.bw α; omega)) hc.hW
  have hn2S := oRT_sN2_le_S E Z
  have hτa := hc.hτa
  refine oRT_bind_eq_le
    (sqrtHi (∑ α, wvec o t (facs o t P Hf) α * wvec o t (facs o t P Hf) α) P.τa) ?_
    (sqrtHiM_val _ _) ?_
  · exact (hk.sq (oRT_S E Z) _ P.τa (by omega) (by omega)).1.trans (oRT_H_le' le_rfl)
  have hnw : sizeQ (sqrtHi (∑ α, wvec o t (facs o t P Hf) α * wvec o t (facs o t P Hf) α) P.τa) ≤
      oRT_sNw E Z := by
    unfold oRT_sNw; exact oRT_sqrtHi_le _ _ hn2 hc.hτa
  have hnwS := oRT_sNw_le_S E Z
  -- `v`
  refine oRT_bind_le ?_ (fun _ => ?_)
  · unfold oRT_bV
    refine oRT_tabM_le _ _ hc.hW (fun α => ?_)
    simp only [time_bind, readV_time, readV_val, divQ, time_charge]
    have h1 := hc.bw α
    have e1 := oRT_op_le (E := E) (Z := Z) (x := sizeQ (wvec o t (facs o t P Hf) α))
      (y := sizeQ (sqrtHi (∑ α, wvec o t (facs o t P Hf) α * wvec o t (facs o t P Hf) α) P.τa))
      (by omega) (by omega)
    have := α.isLt
    omega
  -- `u`
  refine oRT_bind_le (oRT_uvecM o t hc.hW) (fun _ => ?_)
  -- the certified entries
  refine oRT_bind_le ?_ (fun _ => by simp)
  unfold oRT_bEs
  rw [mapL_time]
  have hl := CriticalCounting.Walks.Solve.sum_map_le' (List.finRange o.ent.length)
    (fun i => (do
      let e ← readF o.ent.get i
      let A ← mEntM o t (fun j a => yvec o t (facs o t P Hf) j a)
        (fun j => pmat o t P.σ (facs o t P Hf) j) i
      certEntM e.1 A : TimeM (CEntry V d (wdt o t))).time)
    (oRT_Q E Z + (oRT_bME E Z + oRT_bCE E Z)) (fun i _ => by
      refine oRT_bind_eq_le (o.ent.get i) ?_ rfl ?_
      · rw [readF, time_charge]
        exact oRT_idx_le (by have := i.isLt; have := hc.hm; omega)
      refine oRT_bind_eq_le (mEnt o t P.σ (facs o t P Hf) i) (oRT_mEntM o t P Hf i hc)
        (hv6 _ _ i) ?_
      exact oRT_certEntM _ _ hk hc.hW (fun a b => (hc.bM i a b).trans hb0))
  rw [List.length_finRange] at hl ⊢
  unfold oRT_t1
  have := Nat.mul_le_mul_right (oRT_Q E Z + (oRT_bME E Z + oRT_bCE E Z)) hc.hm
  have := hc.hm
  omega

end Pieces

section Obj

variable {d : ℕ}

private theorem oRT_allQ_mono {n : ℕ} {P Q : ℚ → Prop} {r : LDLRes n} (h : r.AllQ P)
    (hPQ : ∀ q, P q → Q q) : r.AllQ Q := by
  cases r with
  | psd L D => exact ⟨fun i j => hPQ _ (h.1 i j), fun i => hPQ _ (h.2 i)⟩
  | neg x => exact fun i => hPQ _ (h i)

/-- **[PROVED] M2e. Time of the extraction mirror** (frozen statement `outRepAtM_time_le`,
`LOPercNodes.lean:647`; learner.md Lemma 9: "Everything is rational: LDLᵀ, `Ĝ^{-1}` by T1, and only
the brackets of T4"; Lemma 10 certificates), from M1h `outRepAtM_val` and S3a `extract_bits`
(explicit hypotheses, verbatim frozen statements) and the six K-LA interface hypotheses of the
frozen statement. -/
theorem outRepAtM_time_le_proof
    (H_outRepAtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (P : LPrm)
      (Hf : Pt o t),
      (hoPtM o t P (hsPt o t P.ε) Hf).val = hoPt o t P Hf ∧
        (∀ F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ,
          (zcM o t (fun j => vmat o j) F).val = zcoord o t F) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r),
          (zvecM o t s (zcoord o t F) j q).val = zvec o t s F j q) ∧
        (∀ (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin t) (a : Fin (nH o)),
          (yvecM o t F j a).val = yvec o t F j a) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)),
          (pmatM (fun q => zvec o t s F j q)).val = pmat o t s F j) ∧
        (∀ (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length),
          (mEntM o t (fun j a => yvec o t F j a) (fun j => pmat o t s F j) i).val = mEnt o t s F i) ∧
        (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).val = outRepAt o t P Hf)
    (H_extract_bits :
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)) →
      (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C) →
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
        (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
          sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
        (∀ j k a, sizeQ (facs o t P Hf j k a) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q α, sizeQ (zvec o t P.σ (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q α, sizeQ (zvec o t 0 (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q q', sizeQ (ghat o t P.σ (facs o t P Hf) j q q') ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q β, sizeQ (pmat o t P.σ (facs o t P Hf) j q β) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ i α β, sizeQ (mEnt o t P.σ (facs o t P Hf) i α β) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ α, sizeQ (wvec o t (facs o t P Hf) α) ≤ (o.size + t + s + 2) ^ C))
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQM n S).time ≤ (n + s + 2) ^ C)
    (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C)
    (hK_invQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (invQM n A).time ≤ (n + s + 2) ^ C)
    (hK_contrCertOfLDLM_time_le : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (contrCertOfLDLM A).time ≤ (r + s + 2) ^ C)
    (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
      (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
        sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
      (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).time ≤ (o.size + t + s + 2) ^ C  := by
  obtain ⟨C₀, hB⟩ := H_extract_bits hK_ldlQ_bits hK_invQ_bits
  obtain ⟨C₁, hC₁⟩ := hK_ldlQ_bits
  obtain ⟨C₂, hC₂⟩ := hK_ldlQM_time_le
  obtain ⟨C₃, hC₃⟩ := hK_invQ_bits
  obtain ⟨C₄, hC₄⟩ := hK_invQM_time_le
  obtain ⟨C₅, hC₅⟩ := hK_contrCertOfLDLM_time_le
  obtain ⟨C₆, hC₆⟩ := hK_sqrtM_time_le
  have hpow : ∀ {x C : ℕ}, 1 ≤ x → C ≤ C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1 →
      x ^ C ≤ x ^ (C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1) :=
    fun hx hC => Nat.pow_le_pow_right hx hC
  have hk : oRT_K (C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1) := by
    refine ⟨fun n s S hS => ?_, fun n s S hS => ?_, fun n s A hA i j => ?_, fun n s A hA => ?_,
      fun r s A hA => ?_, fun s x τ hx hτ => ?_⟩
    · exact oRT_allQ_mono (hC₁ n s S hS) (fun q hq => hq.trans (hpow (by omega) (by omega)))
    · exact (hC₂ n s S hS).trans (hpow (by omega) (by omega))
    · exact (hC₃ n s A hA i j).trans (hpow (by omega) (by omega))
    · exact (hC₄ n s A hA).trans (hpow (by omega) (by omega))
    · exact (hC₅ r s A hA).trans (hpow (by omega) (by omega))
    · exact ⟨(hC₆ s x τ hx hτ).1.trans (hpow (by omega) (by omega)),
        (hC₆ s x τ hx hτ).2.trans (hpow (by omega) (by omega))⟩
  obtain ⟨K, hK⟩ := oRT_P1_tot (C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1)
  refine ⟨5 * K, ?_⟩
  intro V _ o t P Hf s hP hH
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB V o t P Hf s hP hH
  have hX2 : 2 ≤ o.size + t + s + 2 := by omega
  have hX1 : 1 ≤ o.size + t + s + 2 := by omega
  have hXZ : o.size + t + s + 2 ≤ (o.size + t + s + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hb : ∀ {y : ℕ}, y ≤ (o.size + t + s + 2) ^ C₀ →
      y ≤ oRT_b0 (C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1) ((o.size + t + s + 2) ^ 4) := fun h =>
    h.trans ((hpow hX1 (by omega)).trans (Nat.pow_le_pow_left hXZ _))
  have hlen := oRT_len_le_size o
  have hrs := oRT_r_le_size o
  have hN : nH o ≤ (o.size + t + s + 2) * (o.size + t + s + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hX3 : (o.size + t + s + 2) * ((o.size + t + s + 2) * (o.size + t + s + 2)) ≤
      (o.size + t + s + 2) ^ 4 := by
    have e : (o.size + t + s + 2) * ((o.size + t + s + 2) * (o.size + t + s + 2)) =
        (o.size + t + s + 2) ^ 3 := by ring
    rw [e]; exact Nat.pow_le_pow_right hX1 (by norm_num)
  have hXX : (o.size + t + s + 2) * (o.size + t + s + 2) ≤ (o.size + t + s + 2) ^ 4 :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hX3
  have hW : wdt o t ≤ (o.size + t + s + 2) ^ 4 := by
    show (t + 1) * (nH o + (o.r + 1)) ≤ _
    have h1 : (o.size + 2) * (o.size + 2) ≤ (o.size + t + s + 2) * (o.size + t + s + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : nH o ≤ o.size * o.size := Nat.mul_le_mul hlen hrs
    have h3 : (o.size + 2) * (o.size + 2) = o.size * o.size + 4 * o.size + 4 := by ring
    have h4 : nH o + (o.r + 1) ≤ (o.size + t + s + 2) * (o.size + t + s + 2) := by omega
    exact (Nat.mul_le_mul (by omega) h4).trans hX3
  have hc : oRT_Ctx o t P Hf (C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1) ((o.size + t + s + 2) ^ 4) :=
    { ht := by omega
      hr := by omega
      hm := by omega
      hN := hN.trans hXX
      hW := hW
      ho := by omega
      hlam := (hP _ (by simp)).trans (by omega)
      hε := (hP _ (by simp)).trans (by omega)
      hτ := (hP _ (by simp)).trans (by omega)
      hτa := (hP _ (by simp)).trans (by omega)
      hHf := fun j a b => (hH j a b).trans (by omega)
      bF := fun j k a => hb (b1 j k a)
      bZ := fun j q α => hb (b2 j q α)
      bZ0 := fun j q α => hb (b3 j q α)
      bG := fun j q q' => hb (b4 j q q')
      bP := fun j q β => hb (b5 j q β)
      bM := fun i α β => hb (b6 i α β)
      bw := fun α => hb (b7 α) }
  have h45 : (o.size + t + s + 2) ^ 4 + 2 ≤ (o.size + t + s + 2) ^ 5 := by
    have h16 : 2 ≤ (o.size + t + s + 2) ^ 4 :=
      le_trans hX2 hXZ
    have hm : 2 * (o.size + t + s + 2) ^ 4 ≤ (o.size + t + s + 2) ^ 4 * (o.size + t + s + 2) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hX2
    have e5 : (o.size + t + s + 2) ^ 5 = (o.size + t + s + 2) ^ 4 * (o.size + t + s + 2) :=
      pow_succ _ 4
    omega
  calc (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).time
      ≤ oRT_tot (C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1) ((o.size + t + s + 2) ^ 4) :=
        oRT_main o t P Hf (H_outRepAtM_val o t P Hf) hk hc
    _ ≤ ((o.size + t + s + 2) ^ 4 + 2) ^ K := hK _
    _ ≤ ((o.size + t + s + 2) ^ 5) ^ K := Nat.pow_le_pow_left h45 K
    _ = (o.size + t + s + 2) ^ (5 * K) := by rw [← pow_mul]

end Obj

end CritFPTAS.LOPerc.N
