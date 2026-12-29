import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.SCGenAPI

/-!
# scclkrows ROW-DISC infrastructure (sorry-free) and the plan-v2 split of `row_disc`

**Module of the round-2 planner (2026-12-23).** §§A–M are copied **verbatim** (declarations and
proofs) from the round-1 node file `scclkrowsN_row_disc.lean` (sha256 `50a12981…850f8`, 2958
lines), lines 66–2888, i.e. everything except the two theorems `row_disc_proof` and `row_disc`,
which carry that file's one `sorry`. Only two section docstrings were edited (§I, §J: status
words). So this module is sorry-free, and every sub-node prover of `row_disc` can import it.
§N is new: the frozen plan-v2 sub-statements, their node propositions, two helper statements and
the sorry-free composition `row_disc_of_nodes`. Design report: `reports/SCCLKROWS-design.md` §14.

Source: `proof/clocks.md` §4 (the change of basis, (C9), (C10)) and §5 ("Split only the source of
the long product in (C9). At a row `v` the part with the large source has squared row norm on `𝓑`
bounded by `C(TV')(v)` by testing against a unit vector and using (C13)–(C14) … For the rest expand
both prefix series … the total squared norm of the remaining entries of row `v` on a target set
`U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"), on the discrete clocks of
CLOCK-DISCRETE (`SCClock`).

## Proved here (all `[propext, Classical.choice, Quot.sound]`)

* §A–§M as in the round-1 node file (see its report entry "Prover result: `row_disc`" and addenda
  1–3): posterior bounds, the discrete (C9) for any short part (`row_disc_c9`), the experiment
  `rdM`, `rd_lhs`, `rdRs`, `rd_model_c9`, the pieces `rdTerm`, `rdSS`, `rdLL`, `rdLLp`, `rdRest`,
  `rd_split_inst`, `rd_large_bound`, `row_disc_of_split`, the (C10) layer (§K), **`rd_c13`**
  ((C13) proved, §L), `rd_c9_zero` (§M) and `row_disc_of_c14_rest` (§J).
* §N `rd_c14_of_parts`, `rd_rest_of_parts`, **`row_disc_of_nodes`**: `RowDiscStmt d` from
  `intW_sq_le`, `c11`, `c12_GT`, `c12_act` and the five plan-v2 node propositions.

## Frozen here (plan v2), the open sub-nodes of `row_disc`

* `RdC14oNode` / `RdC14oStmt`: (C14) for `R^o` (diagonal removed), clocks.md §5 first paragraph.
* `RdC14dNode` / `RdC14dStmt`: (C14) for the difference `B_rR^l_r − R^o_r`.
* `RdTermNode` / `RdTermStmt`: the rest bound for the terminal term `E[B Y_δ Bᵀ]`.
* `RdSSNode` / `RdSSStmt`: the rest bound for the short–short term.
* `RdLLsNode` / `RdLLsStmt`: the rest bound for the small-source long–long term.
* Helpers (optional `may_assume` of the three rest nodes): `RdIntWPowStmt` (the `p_*`-moment of
  the interior weights, (C5) iterated) and `RdChainStmt` (the two-arm Hölder–splice bound of
  matched chains of interior-weight pieces, clocks.md (C15) proof).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph
open scoped Matrix

/-! ## §A. Posterior bounds valid for every announced set -/

section post

variable {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}

theorem row_disc_sum_postLaw_le (hM : M.Valid) (A : Finset V) (k : ℕ) :
    ∑ I ∈ indepSets M.G M.S, M.postLaw A k I ≤ 1 := by
  by_cases hA : A ∈ indepSets M.G M.S
  · exact (SCClock.ClockData.sum_postLaw hM hA k).le
  · have h0 : ∀ I ∈ indepSets M.G M.S, M.postLaw A k I = 0 := by
      intro I _
      unfold SCClock.ClockData.postLaw
      rw [if_neg]
      rintro ⟨hAI, hI⟩
      apply hA
      rw [SCClock.mem_indepSets] at hI ⊢
      exact ⟨hAI.trans hI.1, SCClock.ClockData.isIndep_mono hAI hI.2⟩
    rw [sum_eq_zero h0]; norm_num

theorem row_disc_occ_mem (z : V) (I : Finset V) : 0 ≤ SCClock.occ z I ∧ SCClock.occ z I ≤ 1 := by
  unfold SCClock.occ; split_ifs <;> norm_num

theorem row_disc_postMean_mem (hM : M.Valid) (A : Finset V) (k : ℕ) (x : V) :
    0 ≤ M.postMean A k x ∧ M.postMean A k x ≤ 1 := by
  unfold SCClock.ClockData.postMean SCClock.ClockData.postE
  constructor
  · exact sum_nonneg fun I _ =>
      mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A k I) (row_disc_occ_mem x I).1
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * SCClock.occ x I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A k I := sum_le_sum fun I _ => by
          have := SCClock.ClockData.postLaw_nonneg hM A k I
          have := row_disc_occ_mem x I
          nlinarith
      _ ≤ 1 := row_disc_sum_postLaw_le hM A k

theorem row_disc_postE2_mem (hM : M.Valid) (A : Finset V) (k : ℕ) (x z : V) :
    0 ≤ M.postE A k (fun I => SCClock.occ x I * SCClock.occ z I) ∧
      M.postE A k (fun I => SCClock.occ x I * SCClock.occ z I) ≤ M.postMean A k z := by
  unfold SCClock.ClockData.postMean SCClock.ClockData.postE
  constructor
  · exact sum_nonneg fun I _ => mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A k I)
      (mul_nonneg (row_disc_occ_mem x I).1 (row_disc_occ_mem z I).1)
  · exact sum_le_sum fun I _ => by
      have h1 := SCClock.ClockData.postLaw_nonneg hM A k I
      have h2 := row_disc_occ_mem x I
      have h3 := row_disc_occ_mem z I
      have : SCClock.occ x I * SCClock.occ z I ≤ SCClock.occ z I := by nlinarith
      exact mul_le_mul_of_nonneg_left this h1

/-- `|C_k(x,z)| ≤ p_k(z)`, for every announced set. -/
theorem row_disc_abs_postCov_le (hM : M.Valid) (A : Finset V) (k : ℕ) (x z : V) :
    |M.postCov A k x z| ≤ M.postMean A k z := by
  have h1 := row_disc_postE2_mem hM A k x z
  have h2 := row_disc_postMean_mem hM A k x
  have h3 := row_disc_postMean_mem hM A k z
  unfold SCClock.ClockData.postCov
  rw [abs_le]
  constructor <;> nlinarith

theorem row_disc_abs_postCov_le_one (hM : M.Valid) (A : Finset V) (k : ℕ) (x z : V) :
    |M.postCov A k x z| ≤ 1 :=
  (row_disc_abs_postCov_le hM A k x z).trans (row_disc_postMean_mem hM A k z).2

end post

/-! ## §B. Entrywise bounds for matrix products -/

section ent

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem row_disc_ent_mul {X Y : Matrix V V ℝ} {p q : ℝ} (hX : ∀ u w, |X u w| ≤ p)
    (hY : ∀ u w, |Y u w| ≤ q) (u w : V) :
    |(X * Y) u w| ≤ (Fintype.card V : ℝ) * p * q := by
  rw [Matrix.mul_apply]
  calc |∑ y, X u y * Y y w| ≤ ∑ y, |X u y * Y y w| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : V, p * q := sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_mul (hX u y) (hY y w) (abs_nonneg _) ((abs_nonneg _).trans (hX u y))
    _ = (Fintype.card V : ℝ) * p * q := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

theorem row_disc_ent_transpose {X : Matrix V V ℝ} {p : ℝ} (hX : ∀ u w, |X u w| ≤ p) (u w : V) :
    |Xᵀ u w| ≤ p := hX w u

theorem row_disc_ent_smul {X : Matrix V V ℝ} {p : ℝ} (hX : ∀ u w, |X u w| ≤ p) (c : ℝ) (u w : V) :
    |(c • X) u w| ≤ |c| * p := by
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hX u w) (abs_nonneg c)

theorem row_disc_ent_sub {X Y : Matrix V V ℝ} {p q : ℝ} (hX : ∀ u w, |X u w| ≤ p)
    (hY : ∀ u w, |Y u w| ≤ q) (u w : V) : |(X - Y) u w| ≤ p + q := by
  rw [Matrix.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (hX u w) (hY u w))

theorem row_disc_ent_one (u w : V) : |(1 : Matrix V V ℝ) u w| ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> norm_num

end ent

/-! ## §C. The discrete (C9) instance for a generic short part `R^s` (clocks.md §4)

For a clock experiment `M` with positive activities: `R_r = Λ⁻¹C_rP_r^{-1/2}` on the clocked sites
(`rdR`), `A_r = R^s_r P_r^{-1/2} Λ` (`rdAf`), `B_{N::r} = B_r(I + εA_r)` (`rdB`), `R^l = R − R^s`.
The exact identities `R_rR_rᵀ = Pmat` and `A_rY_r = R^s_rR_rᵀ` hold for **every** `R^s`; with a
uniform entry bound on `A_r` and `A_r = 0` from step `K` on, `SCClock.C9.c9_sum_le` gives the
discrete (C9) with remainder `C_n ε`, `C_n = rdCn |V| a_min c_A` (`row_disc_c9`). -/

section c9

variable {V : Type*} [Fintype V] [DecidableEq V] (M : SCClock.ClockData V)

/-- `R_r = Λ⁻¹ C_r P_r^{-1/2}` on the clocked sites (clocks.md §4 "`R_t = Λ⁻¹C_tP_t^{-1/2}`"; zero
for inverse powers at unavailable sites, Lean's `x/0 = 0`). -/
def rdR (r : List (Finset V)) : Matrix V V ℝ := fun x z =>
  if z ∈ M.B then
    M.postCov (SCClock.annSet r) r.length x z /
      (M.a x * Real.sqrt (M.postMean (SCClock.annSet r) r.length z))
  else 0

/-- `P_r^{-1/2} Λ` on the clocked sites (diagonal). -/
def rdD (r : List (Finset V)) : Matrix V V ℝ :=
  Matrix.diagonal fun z =>
    if z ∈ M.B then M.a z / Real.sqrt (M.postMean (SCClock.annSet r) r.length z) else 0

/-- `A_r = R^s_r P_r^{-1/2} Λ` (clocks.md §4 "`A_t = R_t^s P_t^{-1/2} Λ`"). -/
def rdAf (Rs : List (Finset V) → Matrix V V ℝ) (r : List (Finset V)) : Matrix V V ℝ :=
  Rs r * rdD M r

/-- The discrete change of basis `B_[] = I`, `B_{N::r} = B_r (I + ε A_r)` (clocks.md §4
"`B_0 = I`, `B_t' = B_t A_t`"). -/
def rdB (Af : List (Finset V) → Matrix V V ℝ) : List (Finset V) → Matrix V V ℝ
  | [] => 1
  | _ :: r => rdB Af r * (1 + M.ε • Af r)

variable {M}

theorem rdR_mul_transpose (hM : M.Valid) (r : List (Finset V)) :
    rdR M r * (rdR M r)ᵀ = SCClock.C9.Pmat M (SCClock.annSet r) r.length := by
  ext x y
  set A := SCClock.annSet r
  set k := r.length
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, rdR, SCClock.C9.Pmat]
  rw [sum_div]
  rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ M.B)]
  have h0 : ∑ z ∈ univ.filter (fun z => z ∉ M.B),
      (if z ∈ M.B then M.postCov A k x z / (M.a x * Real.sqrt (M.postMean A k z)) else 0) *
        (if z ∈ M.B then M.postCov A k y z / (M.a y * Real.sqrt (M.postMean A k z)) else 0) = 0 :=
    sum_eq_zero fun z hz => by rw [mem_filter] at hz; simp [hz.2]
  rw [h0, add_zero]
  have hf : univ.filter (fun z => z ∈ M.B) = M.B := by ext z; simp
  rw [hf]
  refine sum_congr rfl fun z hz => ?_
  rw [if_pos hz, if_pos hz]
  have hp := (row_disc_postMean_mem hM A k z).1
  rw [SCClock.C9.postCov_symm (M := M) A k y z, div_mul_div_comm,
    show M.a x * Real.sqrt (M.postMean A k z) * (M.a y * Real.sqrt (M.postMean A k z)) =
      M.a x * M.a y * (Real.sqrt (M.postMean A k z) * Real.sqrt (M.postMean A k z)) by ring,
    Real.mul_self_sqrt hp, div_div, mul_comm (M.postMean A k z)]

theorem rdAf_mul_Ymat (hapos : ∀ v, 0 < M.a v) (Rs : List (Finset V) → Matrix V V ℝ)
    (r : List (Finset V)) :
    rdAf M Rs r * SCClock.C9.Ymat M (SCClock.annSet r) r.length = Rs r * (rdR M r)ᵀ := by
  ext x y
  set A := SCClock.annSet r
  set k := r.length
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [rdAf, rdD, Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [rdR, SCClock.C9.Ymat]
  by_cases hz : z ∈ M.B
  · rw [if_pos hz, if_pos hz, SCClock.C9.postCov_symm (M := M) A k z y]
    have ha := (hapos z).ne'
    have hay := (hapos y).ne'
    by_cases hp : Real.sqrt (M.postMean A k z) = 0
    · rw [hp]; simp
    · field_simp
      rfl
  · rw [if_neg hz, if_neg hz]; simp

/-- Entry bound of `B_r`: each step with `A_r ≠ 0` multiplies it by `1 + ε|V|c_A`. -/
theorem rdB_ent (hε : 0 ≤ M.ε) {Af : List (Finset V) → Matrix V V ℝ} {cA : ℝ} (hcA : 0 ≤ cA)
    (hA : ∀ r u w, |Af r u w| ≤ cA) {K : ℕ} (hcut : ∀ r, K ≤ r.length → Af r = 0) :
    ∀ (r : List (Finset V)) (u w : V),
      |rdB M Af r u w| ≤ (1 + M.ε * (Fintype.card V : ℝ) * cA) ^ (min r.length K) := by
  intro r
  induction r with
  | nil => intro u w; simpa [rdB] using row_disc_ent_one u w
  | cons N r ih =>
    intro u w
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hβ : 0 ≤ (1 + M.ε * (Fintype.card V : ℝ) * cA) ^ (min r.length K) :=
      pow_nonneg (by positivity) _
    by_cases hK : K ≤ r.length
    · have h0 := hcut r hK
      have hm : min (N :: r).length K = min r.length K := by
        simp only [List.length_cons]; omega
      rw [hm]
      simp only [rdB, h0, smul_zero, add_zero, Matrix.mul_one]
      exact ih u w
    · have hm : min (N :: r).length K = min r.length K + 1 := by
        simp only [List.length_cons]; omega
      rw [hm, pow_succ]
      simp only [rdB]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      have h1 := row_disc_ent_mul ih (hA r) u w
      calc |rdB M Af r u w + M.ε * (rdB M Af r * Af r) u w|
          ≤ |rdB M Af r u w| + M.ε * |(rdB M Af r * Af r) u w| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hε]
        _ ≤ (1 + M.ε * (Fintype.card V : ℝ) * cA) ^ (min r.length K) +
            M.ε * ((Fintype.card V : ℝ) * (1 + M.ε * (Fintype.card V : ℝ) * cA) ^
              (min r.length K) * cA) :=
            add_le_add (ih u w) (mul_le_mul_of_nonneg_left h1 hε)
        _ = _ := by ring

theorem rdB_ent_exp (hε : 0 ≤ M.ε) {Af : List (Finset V) → Matrix V V ℝ} {cA : ℝ} (hcA : 0 ≤ cA)
    (hA : ∀ r u w, |Af r u w| ≤ cA) {K : ℕ} (hcut : ∀ r, K ≤ r.length → Af r = 0)
    (hKε : (K : ℝ) * M.ε ≤ 1) (r : List (Finset V)) (u w : V) :
    |rdB M Af r u w| ≤ Real.exp ((Fintype.card V : ℝ) * cA) := by
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  refine (rdB_ent hε hcA hA hcut r u w).trans ?_
  have hx : 0 ≤ M.ε * (Fintype.card V : ℝ) * cA := by positivity
  calc (1 + M.ε * (Fintype.card V : ℝ) * cA) ^ (min r.length K)
      ≤ (1 + M.ε * (Fintype.card V : ℝ) * cA) ^ K :=
        pow_le_pow_right₀ (by linarith) (min_le_right _ _)
    _ ≤ Real.exp (M.ε * (Fintype.card V : ℝ) * cA) ^ K := by
        refine pow_le_pow_left₀ (by linarith) ?_ K
        have := Real.add_one_le_exp (M.ε * (Fintype.card V : ℝ) * cA); linarith
    _ = Real.exp ((K : ℝ) * (M.ε * (Fintype.card V : ℝ) * cA)) := (Real.exp_natCast_mul K _).symm
    _ ≤ Real.exp ((Fintype.card V : ℝ) * cA) := by
        apply Real.exp_le_exp.mpr
        have : (K : ℝ) * (M.ε * (Fintype.card V : ℝ) * cA) =
            ((K : ℝ) * M.ε) * ((Fintype.card V : ℝ) * cA) := by ring
        rw [this]
        have h2 : 0 ≤ (Fintype.card V : ℝ) * cA := by positivity
        nlinarith

theorem rd_Ymat_ent (hM : M.Valid) {amin : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v)
    (A : Finset V) (k : ℕ) (u w : V) :
    |SCClock.C9.Ymat M A k u w| ≤ 1 / amin ^ 2 := by
  unfold SCClock.C9.Ymat
  have hau : amin ≤ M.a u := ha u
  have haw : amin ≤ M.a w := ha w
  have hpos : 0 < M.a u * M.a w := mul_pos (lt_of_lt_of_le hamin hau) (lt_of_lt_of_le hamin haw)
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (pow_pos hamin 2)]
  have h1 := row_disc_abs_postCov_le_one hM A k u w
  have : amin ^ 2 ≤ M.a u * M.a w := by nlinarith
  nlinarith [abs_nonneg (M.postCov A k u w)]

theorem rd_Pmat_ent (hM : M.Valid) {amin : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v)
    (A : Finset V) (k : ℕ) (u w : V) :
    |SCClock.C9.Pmat M A k u w| ≤ (Fintype.card V : ℝ) / amin ^ 2 := by
  unfold SCClock.C9.Pmat
  have hau : amin ≤ M.a u := ha u
  have haw : amin ≤ M.a w := ha w
  have hpos : 0 < M.a u * M.a w := mul_pos (lt_of_lt_of_le hamin hau) (lt_of_lt_of_le hamin haw)
  have hterm : ∀ z, |M.postCov A k u z * M.postCov A k z w / M.postMean A k z| ≤ 1 := by
    intro z
    have hp := (row_disc_postMean_mem hM A k z).1
    rcases hp.eq_or_lt with h0 | hpz
    · rw [← h0, div_zero, abs_zero]; norm_num
    · rw [abs_div, abs_mul, abs_of_pos hpz, div_le_one hpz]
      have h1 := row_disc_abs_postCov_le hM A k u z
      have h2 := row_disc_abs_postCov_le_one hM A k z w
      calc |M.postCov A k u z| * |M.postCov A k z w| ≤ M.postMean A k z * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) hpz.le
        _ = M.postMean A k z := mul_one _
  have hsum : |∑ z ∈ M.B, M.postCov A k u z * M.postCov A k z w / M.postMean A k z| ≤
      (Fintype.card V : ℝ) := by
    calc _ ≤ ∑ z ∈ M.B, |M.postCov A k u z * M.postCov A k z w / M.postMean A k z| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ M.B, (1 : ℝ) := sum_le_sum fun z _ => hterm z
      _ = (M.B.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ M.B
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (pow_pos hamin 2)]
  have : amin ^ 2 ≤ M.a u * M.a w := by nlinarith
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith [abs_nonneg (∑ z ∈ M.B, M.postCov A k u z * M.postCov A k z w / M.postMean A k z)]

/-- The remainder constant of the discrete (C9) instance (`row_disc_c9`): with `n = |V|`,
`β_B = e^{n c_A}` (entries of `B_r`), `β = n β_B (1 + c_A)` (entries of `B_r(I + εA_r)`),
`D = n² β_B² (n² c_A² a_min⁻² + 2 n c_A · n a_min⁻² + n² c_A² · n a_min⁻²)`:
`C_n = D + 16 n² β² n² / a_min²`. -/
def rdCn (n amin cA : ℝ) : ℝ :=
  n ^ 2 * Real.exp (n * cA) ^ 2 *
      (n ^ 2 * cA ^ 2 * (1 / amin ^ 2) + 2 * (n * cA * (n / amin ^ 2)) +
        n ^ 2 * cA ^ 2 * (n / amin ^ 2)) +
    16 * n ^ 2 * (n * Real.exp (n * cA) * (1 + cA)) ^ 2 * n * n / amin ^ 2

/-- **The discrete (C9) instance** (clocks.md §4 (C9), on the discrete clocks of CLOCK-DISCRETE),
for any short part `R^s` vanishing from step `K` on, with `A_r = R^s_r P_r^{-1/2}Λ` uniformly
bounded by `c_A`, activities `≥ a_min > 0` and `Kε ≤ 1`:
`|E[B_K Y_K B_Kᵀ](x,y) − Y_0(x,y) − Σ_{k<K} E[ε B_k(R^sR^{sᵀ} − R^lR^{lᵀ})B_kᵀ](x,y)| ≤ C_n ε`
with `C_n = rdCn |V| a_min c_A` (fixed before `ε`, `K`). -/
theorem row_disc_c9 (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) {amin : ℝ}
    (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v) (Rs : List (Finset V) → Matrix V V ℝ) {K : ℕ}
    (hKε : (K : ℝ) * M.ε ≤ 1) (hcut : ∀ r, K ≤ r.length → Rs r = 0) {cA : ℝ} (hcA : 0 ≤ cA)
    (hA : ∀ r u w, |rdAf M Rs r u w| ≤ cA) (x y : V) :
    |∑ r ∈ M.recs K, M.recordProb r *
        (rdB M (rdAf M Rs) r * SCClock.C9.Ymat M (SCClock.annSet r) K *
          (rdB M (rdAf M Rs) r)ᵀ) x y -
        SCClock.C9.Ymat M ∅ 0 x y -
        ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
          (M.ε • (rdB M (rdAf M Rs) r * (Rs r * (Rs r)ᵀ - (rdR M r - Rs r) * (rdR M r - Rs r)ᵀ) *
            (rdB M (rdAf M Rs) r)ᵀ)) x y| ≤
      rdCn (Fintype.card V : ℝ) amin cA * M.ε := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hε0 := hM.eps_nonneg
  have hε1 := hM.eps_le_one
  have hapos : ∀ v, 0 < M.a v := fun v => lt_of_lt_of_le hamin (ha v)
  set Af := rdAf M Rs with hAf_def
  have hAcut : ∀ r, K ≤ r.length → Af r = 0 := by
    intro r hr; rw [hAf_def, rdAf, hcut r hr, Matrix.zero_mul]
  set βB := Real.exp (n * cA) with hβB
  have hβB0 : 0 ≤ βB := (Real.exp_pos _).le
  have hB : ∀ r u w, |rdB M Af r u w| ≤ βB := fun r u w =>
    rdB_ent_exp hε0 hcA hA hAcut hKε r u w
  have hBt : ∀ r u w, |(rdB M Af r)ᵀ u w| ≤ βB := fun r => row_disc_ent_transpose (hB r)
  have hAt : ∀ r u w, |(Af r)ᵀ u w| ≤ cA := fun r => row_disc_ent_transpose (hA r)
  set y0 : ℝ := 1 / amin ^ 2 with hy0
  set p0 : ℝ := n / amin ^ 2 with hp0
  have hy00 : 0 ≤ y0 := by positivity
  have hp00 : 0 ≤ p0 := by positivity
  have hY : ∀ r u w, |SCClock.C9.Ymat M (SCClock.annSet r) r.length u w| ≤ y0 := fun r u w =>
    rd_Ymat_ent hM hamin ha _ _ u w
  have hRR : ∀ r, rdR M r * (rdR M r)ᵀ = SCClock.C9.Pmat M (SCClock.annSet r) r.length :=
    fun r => rdR_mul_transpose hM r
  have hP : ∀ r u w, |(rdR M r * (rdR M r)ᵀ) u w| ≤ p0 := by
    intro r u w; rw [hRR r]; exact rd_Pmat_ent hM hamin ha _ _ u w
  -- the entry bound of `B_r(I + εA_r)`
  have hIA : ∀ r u w, |((1 : Matrix V V ℝ) + M.ε • Af r) u w| ≤ 1 + cA := by
    intro r u w
    rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans (add_le_add (row_disc_ent_one u w) ?_)
    refine (row_disc_ent_smul (hA r) M.ε u w).trans ?_
    rw [abs_of_nonneg hε0]
    calc M.ε * cA ≤ 1 * cA := mul_le_mul_of_nonneg_right hε1 hcA
      _ = cA := one_mul _
  have hL : ∀ r u w, |(rdB M Af r * (1 + M.ε • Af r)) u w| ≤ n * βB * (1 + cA) :=
    fun r u w => row_disc_ent_mul (hB r) (hIA r) u w
  -- the second-order remainder
  set m0 : ℝ := n ^ 2 * cA ^ 2 * y0 + 2 * (n * cA * p0) + n ^ 2 * cA ^ 2 * p0 with hm0
  have hDent : ∀ r u w, |(rdB M Af r * (M.ε ^ 2 • (Af r * SCClock.C9.Ymat M (SCClock.annSet r)
      r.length * (Af r)ᵀ - Af r * (rdR M r * (rdR M r)ᵀ) - rdR M r * (rdR M r)ᵀ * (Af r)ᵀ) -
      M.ε ^ 3 • (Af r * (rdR M r * (rdR M r)ᵀ) * (Af r)ᵀ)) * (rdB M Af r)ᵀ) u w| ≤
      n ^ 2 * βB ^ 2 * m0 * M.ε ^ 2 := by
    intro r u w
    have e1 := row_disc_ent_mul (row_disc_ent_mul (hA r) (hY r)) (hAt r)
    have e2 := row_disc_ent_mul (hA r) (hP r)
    have e3 := row_disc_ent_mul (hP r) (hAt r)
    have e4 := row_disc_ent_mul (row_disc_ent_mul (hA r) (hP r)) (hAt r)
    have eX := row_disc_ent_sub (row_disc_ent_sub e1 e2) e3
    have eS1 := row_disc_ent_smul eX (M.ε ^ 2)
    have eS2 := row_disc_ent_smul e4 (M.ε ^ 3)
    have eM : ∀ u w, |(M.ε ^ 2 • (Af r * SCClock.C9.Ymat M (SCClock.annSet r) r.length *
        (Af r)ᵀ - Af r * (rdR M r * (rdR M r)ᵀ) - rdR M r * (rdR M r)ᵀ * (Af r)ᵀ) -
        M.ε ^ 3 • (Af r * (rdR M r * (rdR M r)ᵀ) * (Af r)ᵀ)) u w| ≤ M.ε ^ 2 * m0 := by
      intro u w
      refine (row_disc_ent_sub eS1 eS2 u w).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ M.ε ^ 2), abs_of_nonneg (by positivity : 0 ≤ M.ε ^ 3)]
      have h3 : M.ε ^ 3 ≤ M.ε ^ 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hε1
      have hq : 0 ≤ n * (n * cA * p0) * cA := by positivity
      calc M.ε ^ 2 * (n * (n * cA * y0) * cA + n * cA * p0 + n * p0 * cA) +
            M.ε ^ 3 * (n * (n * cA * p0) * cA)
          ≤ M.ε ^ 2 * (n * (n * cA * y0) * cA + n * cA * p0 + n * p0 * cA) +
            M.ε ^ 2 * (n * (n * cA * p0) * cA) := add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 hq)
        _ = M.ε ^ 2 * m0 := by rw [hm0]; ring
    have e5 := row_disc_ent_mul (row_disc_ent_mul (hB r) eM) (hBt r) u w
    calc _ ≤ n * (n * βB * (M.ε ^ 2 * m0)) * βB := e5
      _ = n ^ 2 * βB ^ 2 * m0 * M.ε ^ 2 := by ring
  have hmain := SCClock.C9.c9_sum_le hM hεn (rdB M Af) Af (rdR M) Rs (fun r => rdR M r - Rs r)
    rfl (fun N r => rfl) hRR (fun r => by abel) (fun r => rdAf_mul_Ymat hapos Rs r)
    hamin ha hL x y (fun r => hDent r x y) K
  refine hmain.trans ?_
  -- `K D ε² ≤ D ε` and the cardinalities are at most `n`
  have hS : (M.S.card : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast card_le_univ M.S
  have hBS : ((M.B ∩ M.S).card : ℝ) ≤ n := by
    rw [hn_def]; exact_mod_cast card_le_univ (M.B ∩ M.S)
  have hD0 : 0 ≤ n ^ 2 * βB ^ 2 * m0 := by positivity
  have h1 : (K : ℝ) * (n ^ 2 * βB ^ 2 * m0) * M.ε ^ 2 ≤ n ^ 2 * βB ^ 2 * m0 * M.ε := by
    have : (K : ℝ) * (n ^ 2 * βB ^ 2 * m0) * M.ε ^ 2 =
        ((K : ℝ) * M.ε) * (n ^ 2 * βB ^ 2 * m0 * M.ε) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hKε
  have h2 : 16 * n ^ 2 * (n * βB * (1 + cA)) ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) *
      M.ε / amin ^ 2 ≤ 16 * n ^ 2 * (n * βB * (1 + cA)) ^ 2 * n * n / amin ^ 2 * M.ε := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hq : 0 ≤ 16 * n ^ 2 * (n * βB * (1 + cA)) ^ 2 := by positivity
    have hSc : (0 : ℝ) ≤ M.S.card := Nat.cast_nonneg _
    have hBc : (0 : ℝ) ≤ (M.B ∩ M.S).card := Nat.cast_nonneg _
    have := mul_le_mul hS hBS hBc hn
    have := mul_le_mul_of_nonneg_left this hq
    nlinarith
  calc _ ≤ n ^ 2 * βB ^ 2 * m0 * M.ε +
        16 * n ^ 2 * (n * βB * (1 + cA)) ^ 2 * n * n / amin ^ 2 * M.ε := add_le_add h1 h2
    _ = rdCn n amin cA * M.ε := by rw [rdCn, hm0, hy0, hp0, hβB]; ring

end c9

/-! ## §D. The clock experiment of ROW-DISC and the left side (clocks.md §4 "Work on a single fixed
exterior model … Delete zero-activity vertices first, and write `Λ = diag(a_x)` for the positive
initial activities. Use announcements at all remaining sites") -/

section model

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The activities of the experiment: `b` on `T`, `1` off `T` (values off `S = T` never enter the
hard-core law; positivity everywhere gives `a_min > 0`). -/
def rdA (T : Finset V) (b : V → ℝ) : V → ℝ := fun v => if v ∈ T then b v else 1

/-- **The clock experiment of ROW-DISC at grid `j`**: `G[S]` with `S = B = T` (announcements at all
sites of the model), activities `rdA T b`, step `ε_{j+1} = 1 − e^{-δ/(j+1)}` (so `j+1` steps reach
time `δ`, `SCClock.gridT_hit`). -/
def rdM (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ) (j : ℕ) :
    SCClock.ClockData V where
  G := G
  decAdj := inferInstance
  S := T
  B := T
  a := rdA T b
  ε := epsJ δ (j + 1)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ}

theorem rd_eps_facts (hδ : 0 ≤ δ) (j : ℕ) :
    SCClock.gridT (epsJ δ (j + 1)) (j + 1) = δ ∧ 0 ≤ epsJ δ (j + 1) ∧
      epsJ δ (j + 1) ≤ δ / ((j : ℝ) + 1) ∧ epsJ δ (j + 1) < 1 := by
  have h := SCClock.gridT_hit hδ (Nat.succ_pos j)
  unfold epsJ
  push_cast at h ⊢
  exact h

theorem rdM_valid (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) (j : ℕ) : (rdM G T b δ j).Valid where
  a_nonneg v := by
    change 0 ≤ rdA T b v
    unfold rdA; split_ifs
    · exact hb v
    · norm_num
  eps_nonneg := (rd_eps_facts hδ j).2.1
  eps_le_one := (rd_eps_facts hδ j).2.2.2.le

theorem rdM_Keps (hδ : 0 ≤ δ) (j : ℕ) :
    (((j + 1 : ℕ) : ℝ)) * (rdM G T b δ j).ε ≤ δ := by
  change (((j + 1 : ℕ) : ℝ)) * epsJ δ (j + 1) ≤ δ
  have h := (rd_eps_facts hδ j).2.2.1
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  calc ((j : ℝ) + 1) * epsJ δ (j + 1) ≤ ((j : ℝ) + 1) * (δ / ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h hj.le
    _ = δ := by field_simp

theorem rd_amin (hbT : ∀ x ∈ T, 0 < b x) :
    ∃ amin : ℝ, 0 < amin ∧ ∀ v, amin ≤ rdA T b v := by
  have hpos : ∀ v, 0 < rdA T b v := by
    intro v; unfold rdA; split_ifs with h
    · exact hbT v h
    · norm_num
  by_cases hV : Nonempty V
  · obtain ⟨v0, hv0⟩ := Finite.exists_min (rdA T b)
    exact ⟨rdA T b v0, hpos v0, hv0⟩
  · exact ⟨1, one_pos, fun v => (hV ⟨v⟩).elim⟩

theorem rd_amax {d : ℕ} (hbl : ∀ v, b v ≤ lamc d) (v : V) : rdA T b v ≤ max 1 (lamc d) := by
  unfold rdA; split_ifs
  · exact (hbl v).trans (le_max_right _ _)
  · exact le_max_left _ _

/-- `Z_T` depends only on the activities on `T` (for `ncov`). -/
theorem rd_ncov_congr {b b' : V → ℝ} (h : ∀ v ∈ T, b v = b' v) (x y : V) :
    ncov G b T x y = ncov G b' T x y := by
  have hs : ∀ S ⊆ T, SCClock.Zw G b S = SCClock.Zw G b' S := fun S hS =>
    SCClock.Zw_congr (G := G) (fun v hv => h v (hS hv))
  unfold ncov
  rw [hs T le_rfl, hs _ (SCGen.delN_subset (G := G)), hs (delN G T y) (SCGen.delN_subset (G := G)),
    hs (delN G (delN G T x) y) ((SCGen.delN_subset (G := G)).trans (SCGen.delN_subset (G := G)))]

/-- (copy of `N.ncov_mul_eq_hcCov` / `covpoint_bridge`, SCClkRowsNodes / scclkrowsN_covpoint)
`b_x b_y N(x,y) = Cov_T(σ_x, σ_y)` for distinct present sites. -/
theorem rd_bridge {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {x y : V} (hx : x ∈ T)
    (hy : y ∈ T) (hxy : x ≠ y) :
    b x * b y * ncov G b T x y = SCClock.hcCov G b T (SCClock.occ x) (SCClock.occ y) := by
  have hZ := (SCClock.Zw_pos (G := G) hb T).ne'
  have hZx := (SCClock.Zw_pos (G := G) hb (delN G T x)).ne'
  have hocc : (fun J => SCClock.occ y (insert x J)) = SCClock.occ y := by
    funext J
    unfold SCClock.occ
    simp [Finset.mem_insert, Ne.symm hxy]
  unfold SCClock.hcCov
  rw [SCClock.hcE_occ_mul (G := G) hb hx (SCClock.occ y), hocc]
  change _ = SCClock.hcOcc G b T x * SCClock.hcOcc G b (delN G T x) y -
    SCClock.hcOcc G b T x * SCClock.hcOcc G b T y
  rw [SCClock.hcOcc_eq (G := G) hb hx, SCClock.hcOcc_eq (G := G) hb hy]
  unfold ncov
  rw [if_pos ⟨hx, hy, hxy⟩]
  by_cases ha : G.Adj x y
  · have hyd : y ∉ delN G T x := by simp [delN, ha]
    rw [if_pos ha, SCClock.hcOcc_of_notMem (G := G) b hyd]
    field_simp
    ring
  · have hyd : y ∈ delN G T x := by simp [delN, hy, Ne.symm hxy, ha]
    rw [if_neg ha, SCClock.hcOcc_eq (G := G) hb hyd]
    field_simp

/-- At time zero the posterior covariance is the prior one: `C_0 = Cov_{G[S], a}`. -/
theorem rd_postCov_zero {M : SCClock.ClockData V} (hM : M.Valid) (x y : V) :
    M.postCov ∅ 0 x y = SCClock.hcCov M.G M.a M.S (SCClock.occ x) (SCClock.occ y) := by
  have h0 : (∅ : Finset V) ∈ indepSets M.G M.S := SCClock.empty_mem_indepSets M.S
  have hE : ∀ f : Finset V → ℝ, M.postE ∅ 0 f = SCClock.hcE M.G M.a M.S f := by
    intro f
    rw [SCClock.ClockData.postE_eq_hcE hM h0 0 f, SCClock.ClockData.actK_zero,
      SCClock.ClockData.avail_empty]
    simp only [empty_union]
  unfold SCClock.ClockData.postCov SCClock.ClockData.postMean SCClock.hcCov
  rw [hE, hE, hE]

/-- **The left side is `Y_0`** (clocks.md §4: `Y_t = Λ⁻¹C_tΛ⁻¹`, `Y_0 = N` off the diagonal): for
a source `v ∈ T` and any target `x ≠ v`, `N(v,x) = Y_0(v,x)` in the experiment `rdM`. -/
theorem rd_lhs (hb : ∀ v, 0 ≤ b v) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) (j : ℕ) {v x : V}
    (hv : v ∈ T) (hxv : x ≠ v) :
    ncov G b T v x = SCClock.C9.Ymat (rdM G T b δ j) ∅ 0 v x := by
  set M := rdM G T b δ j
  have hM := rdM_valid (G := G) (T := T) hb hδ j
  have ha0 : ∀ u, 0 ≤ rdA T b u := hM.a_nonneg
  have hcongr : ∀ u ∈ T, b u = rdA T b u := fun u hu => by unfold rdA; rw [if_pos hu]
  unfold SCClock.C9.Ymat
  rw [rd_postCov_zero hM]
  change ncov G b T v x = SCClock.hcCov G (rdA T b) T (SCClock.occ v) (SCClock.occ x) /
    (rdA T b v * rdA T b x)
  by_cases hx : x ∈ T
  · have hav : 0 < rdA T b v := by unfold rdA; rw [if_pos hv]; exact hbT v hv
    have hax : 0 < rdA T b x := by unfold rdA; rw [if_pos hx]; exact hbT x hx
    rw [← rd_bridge ha0 hv hx (Ne.symm hxv), rd_ncov_congr hcongr]
    field_simp
  · have h1 : ncov G b T v x = 0 := by unfold ncov; rw [if_neg (fun h => hx h.2.1)]
    have h2 : SCClock.hcCov G (rdA T b) T (SCClock.occ v) (SCClock.occ x) = 0 := by
      rw [← SCGen.covf_eq_hcCov]
      unfold SCGen.covf SCGen.occ2f SCGen.occf
      have e1 : (indepSets G T).filter (fun J => v ∈ J ∧ x ∈ J) = ∅ := by
        refine filter_eq_empty_iff.mpr fun J hJ h => hx ?_
        exact (SCClock.mem_indepSets.mp hJ).1 h.2
      have e2 : (indepSets G T).filter (fun J => x ∈ J) = ∅ := by
        refine filter_eq_empty_iff.mpr fun J hJ h => hx ?_
        exact (SCClock.mem_indepSets.mp hJ).1 h
      rw [e1, e2]; simp
    rw [h1, h2, zero_div]

end model

/-! ## §E. The ordered-path short part `R^s` (clocks.md §4 "split the ordered path sums in `R_t`
into `R_t^s` of lengths at most `t^{-α}` and the complementary `R_t^l`") -/

section cut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Occupancies at nonnegative activities lie in `[0, 1]` (copy of `covpoint_occf_mem`). -/
theorem rd_occf_mem (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (T : Finset V) (j : V) : 0 ≤ SCGen.occf G b T j ∧ SCGen.occf G b T j ≤ 1 := by
  have hZ : 1 ≤ SCGen.Zf G b T := SCGen.one_le_Zf (G := G) hb T
  have hnum0 : 0 ≤ ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v :=
    sum_nonneg fun J _ => prod_nonneg fun v _ => hb v
  have hnum1 : ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v ≤ SCGen.Zf G b T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => prod_nonneg fun v _ => hb v
  unfold SCGen.occf
  exact ⟨div_nonneg hnum0 (by linarith), (div_le_one (by linarith)).2 hnum1⟩

theorem rd_abs_varf_le (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (T : Finset V) (x : V) : |SCGen.varf G b T x| ≤ 1 := by
  have h := rd_occf_mem G hb T x
  unfold SCGen.varf
  rw [abs_le]; constructor <;> nlinarith

theorem rd_abs_opathW_le (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) :
    ∀ Γ : List (Finset V × V), |SCGen.opathW G b Γ| ≤ 1
  | [] => by simp [SCGen.opathW]
  | q :: Γ => by
    have h1 := rd_occf_mem G hb q.1 q.2
    have h2 := rd_abs_opathW_le G hb Γ
    have e : SCGen.opathW G b (q :: Γ) = -SCGen.occf G b q.1 q.2 * SCGen.opathW G b Γ := by
      simp [SCGen.opathW, List.map_cons, List.prod_cons]
    rw [e, abs_mul, abs_neg, abs_of_nonneg h1.1]
    calc SCGen.occf G b q.1 q.2 * |SCGen.opathW G b Γ| ≤ 1 * 1 :=
          mul_le_mul h1.2 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem rd_list_abs_sum_le {α : Type*} (f : α → ℝ) :
    ∀ L : List α, (∀ a ∈ L, |f a| ≤ 1) → |(L.map f).sum| ≤ L.length
  | [], _ => by simp
  | a :: L, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := rd_list_abs_sum_le f L (fun b hb => h b (List.mem_cons_of_mem a hb))
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

/-- A uniform bound on the number of descent paths between any two vertices, over all vertex sets
(a fixed finite maximum; P16 rule 4). -/
def rdNp (ord : Finset V → V → List V) : ℕ :=
  univ.sup (fun q : Finset V × V × V => (SCGen.opaths ord q.1 q.2.1 q.2.2).length)

theorem rd_opaths_length_le (ord : Finset V → V → List V) (S : Finset V) (x z : V) :
    (SCGen.opaths ord S x z).length ≤ rdNp ord :=
  le_sup (f := fun q : Finset V × V × V => (SCGen.opaths ord q.1 q.2.1 q.2.2).length)
    (mem_univ (S, x, z))

variable (M : SCClock.ClockData V)

/-- **The short part `R^s_r`** (clocks.md §4) on the record `r` (`A = annSet r`, `k = |r|`): the
part of the ordered-path formula of `R_r(x,z) = C_r(x,z)/(a_x√p_r(z))` (`SCGen.op_cov` on the
available graph `S − N[A]` at the posterior activities `actK k`) carried by the paths of length at
most `cutL α δ (j+1) k = ⌊t_{k+1}^{-α}⌋`; zero from step `j+1` on (the time horizon `δ`). -/
def rdRs (ord : Finset V → V → List V) (α δ : ℝ) (j : ℕ) (r : List (Finset V)) :
    Matrix V V ℝ := fun x z =>
  if r.length < j + 1 ∧ x ∈ M.avail (SCClock.annSet r) ∧ z ∈ M.B then
    SCGen.varf M.G (M.actK r.length) (M.avail (SCClock.annSet r)) x *
      (((SCGen.opaths ord (M.avail (SCClock.annSet r)) x z).filter
        (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length)).map
          (SCGen.opathW M.G (M.actK r.length))).sum /
      (M.a x * Real.sqrt (M.postMean (SCClock.annSet r) r.length z))
  else 0

variable {M}

theorem rdRs_cut (ord : Finset V → V → List V) (α δ : ℝ) (j : ℕ) (r : List (Finset V))
    (hr : j + 1 ≤ r.length) : rdRs M ord α δ j r = 0 := by
  ext x z
  unfold rdRs
  rw [if_neg (fun h => by omega)]
  rfl

/-- The entry bound of `A_r = R^s_r P_r^{-1/2}Λ` from activities in `[a_min, a_max]` and a lower
bound `p_m` on the nonzero clocked occupancies before the horizon. -/
theorem rdAf_rdRs_ent (hM : M.Valid) (ord : Finset V → V → List V) (α δ : ℝ) (j : ℕ)
    {amin amax pm : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v) (hamax : ∀ v, M.a v ≤ amax)
    (hpm : 0 < pm)
    (hp : ∀ r : List (Finset V), r.length < j + 1 → ∀ w ∈ M.B,
      M.postMean (SCClock.annSet r) r.length w = 0 ∨ pm ≤ M.postMean (SCClock.annSet r) r.length w)
    (r : List (Finset V)) (x w : V) :
    |rdAf M (rdRs M ord α δ j) r x w| ≤ (rdNp ord : ℝ) * amax / (amin * pm) := by
  have hamax0 : 0 ≤ amax := (hM.a_nonneg w).trans (hamax w)
  have hc0 : 0 ≤ (rdNp ord : ℝ) * amax / (amin * pm) := by positivity
  unfold rdAf rdD
  rw [Matrix.mul_diagonal]
  unfold rdRs
  set A := SCClock.annSet r
  set k := r.length
  by_cases hc : k < j + 1 ∧ x ∈ M.avail A ∧ w ∈ M.B
  · rw [if_pos hc, if_pos hc.2.2]
    set p := M.postMean A k w
    have hp0 : 0 ≤ p := (row_disc_postMean_mem hM A k w).1
    rcases hp r hc.1 w hc.2.2 with h0 | hge
    · rw [show p = 0 from h0]; simp [hc0]
    · have hpp : 0 < p := lt_of_lt_of_le hpm hge
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
      have hsq0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpp
      have hax : 0 < M.a x := lt_of_lt_of_le hamin (ha x)
      have hact : ∀ v, 0 ≤ M.actK k v := SCClock.ClockData.actK_nonneg hM k
      set L := (SCGen.opaths ord (M.avail A) x w).filter
        (fun Γ => Γ.length ≤ cutL α δ (j + 1) k)
      set Ss := (L.map (SCGen.opathW M.G (M.actK k))).sum
      have hSs : |Ss| ≤ (rdNp ord : ℝ) := by
        refine (rd_list_abs_sum_le _ L (fun Γ _ => rd_abs_opathW_le M.G hact Γ)).trans ?_
        exact_mod_cast (List.length_filter_le _ _).trans (rd_opaths_length_le ord _ x w)
      have hv := rd_abs_varf_le M.G hact (M.avail A) x
      have e : SCGen.varf M.G (M.actK k) (M.avail A) x * Ss / (M.a x * Real.sqrt p) *
          (M.a w / Real.sqrt p) = SCGen.varf M.G (M.actK k) (M.avail A) x * Ss * M.a w /
            (M.a x * p) := by
        rw [div_mul_div_comm, mul_assoc (M.a x), hsq]
      rw [e, abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hax hpp),
        abs_of_nonneg (hM.a_nonneg w)]
      rw [div_le_div_iff₀ (mul_pos hax hpp) (mul_pos hamin hpm)]
      have h1 : |SCGen.varf M.G (M.actK k) (M.avail A) x| * |Ss| * M.a w ≤
          1 * (rdNp ord : ℝ) * amax :=
        mul_le_mul (mul_le_mul hv hSs (abs_nonneg _) zero_le_one) (hamax w) (hM.a_nonneg w)
          (by positivity)
      have h2 : amin * pm ≤ M.a x * p := mul_le_mul (ha x) hge hpm.le hax.le
      have hN : (0 : ℝ) ≤ (rdNp ord : ℝ) * amax := by positivity
      calc |SCGen.varf M.G (M.actK k) (M.avail A) x| * |Ss| * M.a w * (amin * pm)
          ≤ (1 * (rdNp ord : ℝ) * amax) * (M.a x * p) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (rdNp ord : ℝ) * amax * (M.a x * p) := by ring
  · rw [if_neg hc]; simp [hc0]

end cut

/-! ## §F. The discrete (C9) for the model, with remainder `C_n/(j+1)` -/

section modelc9

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rd_postLaw_eq_zero {M : SCClock.ClockData V} {A : Finset V} (hA : A ∉ indepSets M.G M.S)
    (k : ℕ) (I : Finset V) : M.postLaw A k I = 0 := by
  unfold SCClock.ClockData.postLaw
  rw [if_neg]
  rintro ⟨hAI, hI⟩
  apply hA
  rw [SCClock.mem_indepSets] at hI ⊢
  exact ⟨hAI.trans hI.1, SCClock.ClockData.isIndep_mono hAI hI.2⟩

/-- The posterior occupancy of a site is `0` (unavailable, or an impossible record), `1`
(announced), or the hard-core occupancy on the available graph. -/
theorem rd_postMean_cases {M : SCClock.ClockData V} (hM : M.Valid) (A : Finset V) (k : ℕ)
    (w : V) :
    M.postMean A k w = 0 ∨ M.postMean A k w = 1 ∨
      (w ∈ M.avail A ∧ M.postMean A k w = SCClock.hcOcc M.G (M.actK k) (M.avail A) w) := by
  by_cases hA : A ∈ indepSets M.G M.S
  · by_cases hwA : w ∈ A
    · right; left
      rw [← SCClock.ClockData.sum_postLaw hM hA k]
      unfold SCClock.ClockData.postMean SCClock.ClockData.postE
      refine sum_congr rfl fun I _ => ?_
      by_cases h0 : M.postLaw A k I = 0
      · simp [h0]
      · have hAI : A ⊆ I := by
          unfold SCClock.ClockData.postLaw at h0
          split_ifs at h0 with hI
          · exact hI.1
          · exact absurd rfl h0
        simp [SCClock.occ, hAI hwA]
    · by_cases hwav : w ∈ M.avail A
      · right; right
        refine ⟨hwav, ?_⟩
        unfold SCClock.ClockData.postMean
        rw [SCClock.ClockData.postE_eq_hcE hM hA k]
        unfold SCClock.hcOcc
        congr 1
        funext J
        unfold SCClock.occ
        simp [mem_union, hwA]
      · left
        have h0 := (row_disc_postMean_mem hM A k w).1
        by_contra hne
        exact hwav (SCClock.ClockData.mem_avail_of_postMean_pos hM k hwA (lt_of_le_of_ne h0 (Ne.symm hne)))
  · left
    unfold SCClock.ClockData.postMean SCClock.ClockData.postE
    exact sum_eq_zero fun I _ => by rw [rd_postLaw_eq_zero hA k I, zero_mul]

/-- `Z ≤ 2^n c_max^n` for activities in `[0, c_max]`, `c_max ≥ 1`. -/
theorem rd_Zw_le (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℝ} (hc0 : ∀ v, 0 ≤ c v)
    {cmax : ℝ} (hcm : ∀ v, c v ≤ cmax) (h1 : 1 ≤ cmax) (S : Finset V) :
    SCClock.Zw G c S ≤ 2 ^ Fintype.card V * cmax ^ Fintype.card V := by
  unfold SCClock.Zw
  have hterm : ∀ J ∈ indepSets G S, ∏ v ∈ J, c v ≤ cmax ^ Fintype.card V := by
    intro J _
    calc ∏ v ∈ J, c v ≤ ∏ _v ∈ J, cmax := prod_le_prod₀ (fun v _ => hc0 v) (fun v _ => hcm v)
      _ = cmax ^ J.card := prod_const _
      _ ≤ cmax ^ Fintype.card V := pow_le_pow_right₀ h1 (card_le_univ J)
  have hcard : ((indepSets G S).card : ℝ) ≤ 2 ^ Fintype.card V := by
    have h := (card_filter_le S.powerset (IsIndep G)).trans_eq (card_powerset S)
    have h' : (indepSets G S).card ≤ 2 ^ Fintype.card V :=
      h.trans (Nat.pow_le_pow_right (by norm_num) (card_le_univ S))
    exact_mod_cast h'
  calc ∑ J ∈ indepSets G S, ∏ v ∈ J, c v ≤ ∑ _J ∈ indepSets G S, cmax ^ Fintype.card V :=
        sum_le_sum hterm
    _ = ((indepSets G S).card : ℝ) * cmax ^ Fintype.card V := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card V * cmax ^ Fintype.card V :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg (by linarith) _)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The occupancy lower bound of the model before the horizon: every nonzero clocked posterior
occupancy is at least `p_m = min 1 (a_min e^{-δ} / (2^n a_max^n))`. -/
theorem rd_model_pm {amin amax : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ rdA T b v)
    (hamax : ∀ v, rdA T b v ≤ amax) (h1 : 1 ≤ amax) (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) (j : ℕ)
    (r : List (Finset V)) (hr : r.length < j + 1) (w : V) (hw : w ∈ (rdM G T b δ j).B) :
    (rdM G T b δ j).postMean (SCClock.annSet r) r.length w = 0 ∨
      min 1 (amin * Real.exp (-δ) / (2 ^ Fintype.card V * amax ^ Fintype.card V)) ≤
        (rdM G T b δ j).postMean (SCClock.annSet r) r.length w := by
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid hb hδ j
  rcases rd_postMean_cases hM (SCClock.annSet r) r.length w with h0 | h1' | ⟨hwav, heq⟩
  · exact Or.inl h0
  · right; rw [h1']; exact min_le_left _ _
  · right
    refine (min_le_right _ _).trans ?_
    rw [heq]
    set k := r.length
    set S' := M.avail (SCClock.annSet r)
    have hact0 : ∀ v, 0 ≤ M.actK k v := SCClock.ClockData.actK_nonneg hM k
    have hε := rd_eps_facts hδ j
    have h1ε : 0 ≤ 1 - M.ε := by change 0 ≤ 1 - epsJ δ (j + 1); linarith [hε.2.2.2]
    have hpow1 : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
    have hactle : ∀ v, M.actK k v ≤ amax := by
      intro v; unfold SCClock.ClockData.actK
      split_ifs
      · calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow1 (hM.a_nonneg v)
          _ = M.a v := mul_one _
          _ ≤ amax := hamax v
      · exact hamax v
    have hpowK : Real.exp (-δ) ≤ (1 - M.ε) ^ k := by
      have e : (1 - M.ε) ^ (j + 1) = Real.exp (-δ) := by
        change (1 - epsJ δ (j + 1)) ^ (j + 1) = Real.exp (-δ)
        rw [SCClock.one_sub_pow_eq_exp_gridT hε.2.2.2, hε.1]
      rw [← e]
      exact pow_le_pow_of_le_one h1ε (by linarith [hM.eps_nonneg]) hr.le
    have hactw : amin * Real.exp (-δ) ≤ M.actK k w := by
      unfold SCClock.ClockData.actK
      rw [if_pos hw]
      exact mul_le_mul (ha w) hpowK (Real.exp_pos _).le (hM.a_nonneg w)
    have hwS : w ∈ S' := hwav
    rw [SCClock.hcOcc_eq (G := M.G) hact0 hwS]
    have hZ1 : 1 ≤ SCClock.Zw M.G (M.actK k) (delN M.G S' w) := SCClock.one_le_Zw hact0 _
    have hZle := rd_Zw_le M.G hact0 hactle h1 S'
    have hZpos : 0 < SCClock.Zw M.G (M.actK k) S' := SCClock.Zw_pos hact0 _
    have hD : 0 < (2 : ℝ) ^ Fintype.card V * amax ^ Fintype.card V := by positivity
    rw [div_le_div_iff₀ hD hZpos]
    have hn0 : 0 ≤ amin * Real.exp (-δ) := by positivity
    calc amin * Real.exp (-δ) * SCClock.Zw M.G (M.actK k) S'
        ≤ M.actK k w * (2 ^ Fintype.card V * amax ^ Fintype.card V) :=
          mul_le_mul hactw hZle hZpos.le (hact0 w)
      _ ≤ M.actK k w * SCClock.Zw M.G (M.actK k) (delN M.G S' w) *
            (2 ^ Fintype.card V * amax ^ Fintype.card V) := by
          have := mul_le_mul_of_nonneg_left hZ1 (hact0 w)
          nlinarith

/-- **The discrete (C9) for the model with the ordered-path short part** (clocks.md §4 (C9);
design log §5.3 item 1): for an exterior-model `(T, b)` with activities in `[0, λ_c]`, positive on
`T`, a time `δ ∈ [0, 1]`, a slot order and any `α`, there is an instance constant `C_n` (fixed
before the grid `j`) such that at every grid `j` with `2|T|ε_{j+1} ≤ 1` and all `x, y`:
`|E[B_{j+1}Y_{j+1}B_{j+1}ᵀ](x,y) − Y_0(x,y) − Σ_{k≤j} E[ε B_k(R^sR^{sᵀ} − R^lR^{lᵀ})B_kᵀ](x,y)| ≤
C_n/(j+1)`. -/
theorem rd_model_c9 {d : ℕ} (hb : ∀ v, 0 ≤ b v) (hbl : ∀ v, b v ≤ lamc d)
    (hbT : ∀ x ∈ T, 0 < b x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ord : Finset V → V → List V)
    (α : ℝ) : ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ j : ℕ, 2 * (T.card : ℝ) * epsJ δ (j + 1) ≤ 1 → ∀ x y : V,
      |∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
          (rdB (rdM G T b δ j) (rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) ord α δ j)) r *
            SCClock.C9.Ymat (rdM G T b δ j) (SCClock.annSet r) (j + 1) *
            (rdB (rdM G T b δ j) (rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) ord α δ j)) r)ᵀ) x y -
        SCClock.C9.Ymat (rdM G T b δ j) ∅ 0 x y -
        ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ((rdM G T b δ j).ε •
            (rdB (rdM G T b δ j) (rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) ord α δ j)) r *
              (rdRs (rdM G T b δ j) ord α δ j r * (rdRs (rdM G T b δ j) ord α δ j r)ᵀ -
                (rdR (rdM G T b δ j) r - rdRs (rdM G T b δ j) ord α δ j r) *
                  (rdR (rdM G T b δ j) r - rdRs (rdM G T b δ j) ord α δ j r)ᵀ) *
              (rdB (rdM G T b δ j) (rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) ord α δ j)) r)ᵀ))
            x y| ≤ Cn / ((j : ℝ) + 1) := by
  obtain ⟨amin, hamin, ha⟩ := rd_amin hbT
  set amax : ℝ := max 1 (lamc d)
  have hamax : ∀ v, rdA T b v ≤ amax := rd_amax hbl
  have h1 : 1 ≤ amax := le_max_left _ _
  set n : ℕ := Fintype.card V
  set pm : ℝ := min 1 (amin * Real.exp (-δ) / (2 ^ n * amax ^ n))
  have hpm : 0 < pm := lt_min one_pos (by positivity)
  set cA : ℝ := (rdNp ord : ℝ) * amax / (amin * pm)
  have hcA : 0 ≤ cA := by positivity
  set Cn : ℝ := rdCn (n : ℝ) amin cA
  have hCn : 0 ≤ Cn := by
    simp only [Cn, rdCn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    positivity
  refine ⟨Cn, hCn, fun j hεn x y => ?_⟩
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid hb hδ0 j
  have hKε : (((j + 1 : ℕ) : ℝ)) * M.ε ≤ 1 := (rdM_Keps hδ0 j).trans hδ1
  have hA : ∀ r u w, |rdAf M (rdRs M ord α δ j) r u w| ≤ cA := fun r u w =>
    rdAf_rdRs_ent hM ord α δ j hamin ha hamax hpm
      (fun r hr w hw => rd_model_pm hamin ha hamax h1 hb hδ0 j r hr w hw) r u w
  have hmain := row_disc_c9 hM hεn hamin ha (rdRs M ord α δ j) hKε
    (fun r hr => rdRs_cut ord α δ j r hr) hcA hA x y
  refine hmain.trans ?_
  have hε := (rd_eps_facts hδ0 j).2.2.1
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hεj : M.ε ≤ 1 / ((j : ℝ) + 1) := by
    change epsJ δ (j + 1) ≤ 1 / ((j : ℝ) + 1)
    exact hε.trans (div_le_div_of_nonneg_right hδ1 hj.le)
  calc Cn * M.ε ≤ Cn * (1 / ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hεj hCn
    _ = Cn / ((j : ℝ) + 1) := by rw [mul_one_div]

end modelc9

/-! ## §G. The split of the discrete (C9) (clocks.md §5 "Split only the source of the long product
in (C9)") and the pieces of ROW-DISC

At the model `(G, T, b)` and grid `j` (experiment `rdM G T b δ j`, canonical slot order `rdOrd G`):
`R^s = rdRs`, `R^l = R − R^s` (`rdRl`), the **large-source long part** `R^{l,+}` (`rdRlp`: the
long ordered paths whose source row is large at the dyadic scale of their length, exterior.tex
Lemma `blockrows` "Call the row large precisely when this sum at its scale is positive"),
`B = rdBm`. The four (C9) pieces at `(v, x)`:
* `rdTerm` `= E[B_{j+1} Y_{j+1} B_{j+1}ᵀ]`, `rdSS` `= Σ_k E[ε (BR^s)(BR^s)ᵀ]`,
  `rdLL` `= Σ_k E[ε (BR^l)(BR^l)ᵀ]`;
* `rdLLp` `= Σ_k E[ε (BR^{l,+})(BR^l)ᵀ]` (the large-source part, bounded by (C13)–(C14));
* `rdRest` `= rdTerm − rdSS + rdLL − rdLLp` (the rest, bounded by (C15)–(C16)). -/

section split

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The canonical slot order (`SCGen.isSlotOrder_canon`). -/
def rdOrd (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → V → List V :=
  fun T v => ((T.erase v).filter (G.Adj v)).toList

theorem rdOrd_isSlotOrder (G : SimpleGraph V) [DecidableRel G.Adj] :
    SCGen.IsSlotOrder G (rdOrd G) := SCGen.isSlotOrder_canon

variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ)
  (A M' : ℝ) (j : ℕ)

/-- **`R^{l,+}_r`**: the long ordered paths (length `> cutL α δ (j+1) k`) whose source row `x` is
large at the dyadic scale `⌊log₂ |Γ|⌋` (`IsLargeRow G d A M'`), in the normalization of `rdR`
(clocks.md (C13) "for any subset of the long main blocks restricted to their large starting
rows"). -/
def rdRlp (r : List (Finset V)) : Matrix V V ℝ := fun x z =>
  if r.length < j + 1 ∧ x ∈ (rdM G T b δ j).avail (SCClock.annSet r) ∧ z ∈ (rdM G T b δ j).B then
    SCGen.varf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r)) x *
      (((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter
        (fun Γ => cutL α δ (j + 1) r.length < Γ.length ∧
          IsLargeRow G d A M' (Nat.log 2 Γ.length) x)).map
          (SCGen.opathW G ((rdM G T b δ j).actK r.length))).sum /
      ((rdM G T b δ j).a x *
        Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z))
  else 0

/-- `R^l_r = R_r − R^s_r`. -/
def rdRl (r : List (Finset V)) : Matrix V V ℝ :=
  rdR (rdM G T b δ j) r - rdRs (rdM G T b δ j) (rdOrd G) α δ j r

/-- `B_r` of the model. -/
def rdBm (r : List (Finset V)) : Matrix V V ℝ :=
  rdB (rdM G T b δ j) (rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) (rdOrd G) α δ j)) r

/-- The terminal term `E[B_{j+1} Y_{j+1} B_{j+1}ᵀ](v,x)`. -/
def rdTerm (v x : V) : ℝ :=
  ∑ r ∈ (rdM G T b δ j).recs (j + 1), (rdM G T b δ j).recordProb r *
    (rdBm G T b α δ j r * SCClock.C9.Ymat (rdM G T b δ j) (SCClock.annSet r) (j + 1) *
      (rdBm G T b α δ j r)ᵀ) v x

/-- The short–short term `Σ_{k≤j} E[ε (B_kR^s_k)(B_kR^s_k)ᵀ](v,x)`. -/
def rdSS (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε • (rdBm G T b α δ j r *
      (rdRs (rdM G T b δ j) (rdOrd G) α δ j r * (rdRs (rdM G T b δ j) (rdOrd G) α δ j r)ᵀ) *
        (rdBm G T b α δ j r)ᵀ)) v x

/-- The long–long term `Σ_{k≤j} E[ε (B_kR^l_k)(B_kR^l_k)ᵀ](v,x)`. -/
def rdLL (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε • (rdBm G T b α δ j r *
      (rdRl G T b α δ j r * (rdRl G T b α δ j r)ᵀ) * (rdBm G T b α δ j r)ᵀ)) v x

/-- **The large-source part** `Σ_{k≤j} E[ε (B_kR^{l,+}_k)(B_kR^l_k)ᵀ](v,x)` (clocks.md §5 "At a
row `v` the part with the large source"). -/
def rdLLp (v x : V) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε • (rdBm G T b α δ j r *
      (rdRlp G T b α δ d A M' j r * (rdRl G T b α δ j r)ᵀ) * (rdBm G T b α δ j r)ᵀ)) v x

/-- **The rest** (clocks.md §5 "For the rest expand both prefix series"): terminal, short–short and
small-source long–long terms. -/
def rdRest (v x : V) : ℝ :=
  rdTerm G T b α δ j v x - rdSS G T b α δ j v x + rdLL G T b α δ j v x -
    rdLLp G T b α δ d A M' j v x

variable {G T b α δ d A M' j}

theorem rd_sum_sub {M : SCClock.ClockData V} (K : ℕ) (Bf X Y : List (Finset V) → Matrix V V ℝ)
    (v x : V) :
    ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
        (M.ε • (Bf r * (X r - Y r) * (Bf r)ᵀ)) v x =
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * (M.ε • (Bf r * X r * (Bf r)ᵀ)) v x -
        ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * (M.ε • (Bf r * Y r * (Bf r)ᵀ)) v x := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.sub_apply, mul_sub]

/-- **(C9) split at a row** (instance level): for a source `v ∈ T` and targets `U ∌ v`, at every
grid with `2|T|ε_{j+1} ≤ 1`,
`Σ_{x∈U} N(v,x)² ≤ 3 Σ_{x∈U} rdLLp(v,x)² + 3 Σ_{x∈U} rdRest(v,x)² + C_n/(j+1)`. -/
theorem rd_split_inst (hb : ∀ v, 0 ≤ b v) (hbl : ∀ v, b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {v : V} (hv : v ∈ T) (U : Finset V) (hvU : v ∉ U) :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ j : ℕ, 2 * (T.card : ℝ) * epsJ δ (j + 1) ≤ 1 →
      ∑ x ∈ U, ncov G b T v x ^ 2 ≤
        3 * ∑ x ∈ U, rdLLp G T b α δ d A M' j v x ^ 2 +
          3 * ∑ x ∈ U, rdRest G T b α δ d A M' j v x ^ 2 + Cn / ((j : ℝ) + 1) := by
  obtain ⟨C0, hC0, hc9⟩ := rd_model_c9 (G := G) (d := d) hb hbl hbT hδ0 hδ1 (rdOrd G) α
  refine ⟨3 * (U.card : ℝ) * C0 ^ 2, by positivity, fun j hεn => ?_⟩
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have key : ∀ x ∈ U, ncov G b T v x ^ 2 ≤
      3 * rdLLp G T b α δ d A M' j v x ^ 2 + 3 * rdRest G T b α δ d A M' j v x ^ 2 +
        3 * (C0 ^ 2 / ((j : ℝ) + 1)) := by
    intro x hx
    have hxv : x ≠ v := fun h => hvU (h ▸ hx)
    have hlhs := rd_lhs (G := G) hb hbT hδ0 j hv hxv
    have he := hc9 j hεn v x
    rw [rd_sum_sub] at he
    set e := rdTerm G T b α δ j v x - SCClock.C9.Ymat (rdM G T b δ j) ∅ 0 v x -
      (rdSS G T b α δ j v x - rdLL G T b α δ j v x) with he_def
    have he' : |e| ≤ C0 / ((j : ℝ) + 1) := he
    have hid : ncov G b T v x = rdLLp G T b α δ d A M' j v x +
        rdRest G T b α δ d A M' j v x - e := by
      rw [hlhs, he_def, rdRest]; ring
    have hesq : e ^ 2 ≤ C0 ^ 2 / ((j : ℝ) + 1) := by
      have h1 : e ^ 2 ≤ (C0 / ((j : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg e) he' 2
      refine h1.trans ?_
      rw [div_pow]
      apply div_le_div_of_nonneg_left (sq_nonneg _) hj
      nlinarith
    rw [hid]
    nlinarith [sq_nonneg (rdLLp G T b α δ d A M' j v x - rdRest G T b α δ d A M' j v x),
      sq_nonneg (rdLLp G T b α δ d A M' j v x + e), sq_nonneg (rdRest G T b α δ d A M' j v x + e)]
  calc ∑ x ∈ U, ncov G b T v x ^ 2
      ≤ ∑ x ∈ U, (3 * rdLLp G T b α δ d A M' j v x ^ 2 + 3 * rdRest G T b α δ d A M' j v x ^ 2 +
          3 * (C0 ^ 2 / ((j : ℝ) + 1))) := sum_le_sum key
    _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
        ring

end split

/-! ## §H. The large-source part by testing against a vector (clocks.md §5 "bounded by `C(TV')(v)`
by testing against a unit vector and using (C13)–(C14)") -/

section large

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted Cauchy–Schwarz over a finite index set and the vertices. -/
theorem rd_cs1 {ι : Type*} (σ : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ σ, 0 ≤ w i)
    (a c : ι → V → ℝ) :
    (∑ i ∈ σ, w i * ∑ z, a i z * c i z) ^ 2 ≤
      (∑ i ∈ σ, w i * ∑ z, a i z ^ 2) * (∑ i ∈ σ, w i * ∑ z, c i z ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (σ ×ˢ (univ : Finset V))
    (fun q => Real.sqrt (w q.1) * a q.1 q.2) (fun q => Real.sqrt (w q.1) * c q.1 q.2)
  have e1 : ∑ q ∈ σ ×ˢ (univ : Finset V), Real.sqrt (w q.1) * a q.1 q.2 *
      (Real.sqrt (w q.1) * c q.1 q.2) = ∑ i ∈ σ, w i * ∑ z, a i z * c i z := by
    rw [sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have := Real.mul_self_sqrt (hw i hi)
    calc Real.sqrt (w i) * a i z * (Real.sqrt (w i) * c i z)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (a i z * c i z) := by ring
      _ = w i * (a i z * c i z) := by rw [this]
  have e2 : ∀ g : ι → V → ℝ, ∑ q ∈ σ ×ˢ (univ : Finset V), (Real.sqrt (w q.1) * g q.1 q.2) ^ 2 =
      ∑ i ∈ σ, w i * ∑ z, g i z ^ 2 := by
    intro g
    rw [sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2 a, e2 c] at h
  exact h

/-- The double-sum form of `rd_cs1` (steps `k`, then records `r`). -/
theorem rd_cs2 {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ) (w : ι → κ → ℝ)
    (hw : ∀ i ∈ s, ∀ k ∈ t i, 0 ≤ w i k) (a c : ι → κ → V → ℝ) :
    (∑ i ∈ s, ∑ k ∈ t i, w i k * ∑ z, a i k z * c i k z) ^ 2 ≤
      (∑ i ∈ s, ∑ k ∈ t i, w i k * ∑ z, a i k z ^ 2) *
        (∑ i ∈ s, ∑ k ∈ t i, w i k * ∑ z, c i k z ^ 2) := by
  have h := rd_cs1 (s.sigma t) (fun p => w p.1 p.2)
    (fun p hp => by rw [mem_sigma] at hp; exact hw p.1 hp.1 p.2 hp.2)
    (fun p => a p.1 p.2) (fun p => c p.1 p.2)
  simp only [sum_sigma] at h
  exact h

/-- **The large-source part, tested against a vector.** If the left factor (C13) is at most `X`
and the right factor (C14) is at most `C₁₄‖f‖²` for every `f` supported in `U`, then
`Σ_{x∈U} (Σ_k E[ε (B R^{l,+})(B R^l)ᵀ](v,x))² ≤ C₁₄ X`. -/
theorem rd_large_bound {M : SCClock.ClockData V} (hM : M.Valid) (K : ℕ)
    (Bf Xp Xl : List (Finset V) → Matrix V V ℝ) (v : V) (U : Finset V) {C14 X : ℝ}
    (hC14 : 0 ≤ C14)
    (hX : ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        ∑ z, ((Bf r * Xp r) v z) ^ 2 ≤ X)
    (hY : ∀ f : V → ℝ, (∀ x, x ∉ U → f x = 0) →
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        ∑ z, (∑ x, (Bf r * Xl r) x z * f x) ^ 2 ≤ C14 * ∑ x, f x ^ 2) :
    ∑ x ∈ U, (∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
        (M.ε • (Bf r * (Xp r * (Xl r)ᵀ) * (Bf r)ᵀ)) v x) ^ 2 ≤ C14 * X := by
  set L : V → ℝ := fun x => ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
    (M.ε • (Bf r * (Xp r * (Xl r)ᵀ) * (Bf r)ᵀ)) v x with hL
  set S := ∑ x ∈ U, L x ^ 2 with hS
  set f : V → ℝ := fun x => if x ∈ U then L x else 0 with hf
  have hfU : ∀ x, x ∉ U → f x = 0 := fun x hx => by simp [hf, hx]
  have hw : ∀ k ∈ range K, ∀ r ∈ M.recs k, 0 ≤ M.recordProb r * M.ε := fun k _ r _ =>
    mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r) hM.eps_nonneg
  have hent : ∀ r x, (M.ε • (Bf r * (Xp r * (Xl r)ᵀ) * (Bf r)ᵀ)) v x =
      M.ε * ∑ z, (Bf r * Xp r) v z * (Bf r * Xl r) x z := by
    intro r x
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    have e : Bf r * (Xp r * (Xl r)ᵀ) * (Bf r)ᵀ = (Bf r * Xp r) * (Bf r * Xl r)ᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_apply]
    rfl
  have hfsq : ∑ x, f x ^ 2 = S := by
    rw [hS, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ U)]
    have h0 : ∑ x ∈ univ.filter (fun x => x ∉ U), f x ^ 2 = 0 :=
      sum_eq_zero fun x hx => by rw [mem_filter] at hx; simp [hf, hx.2]
    rw [h0, add_zero]
    have hfu : univ.filter (fun x => x ∈ U) = U := by ext x; simp
    rw [hfu]
    exact sum_congr rfl fun x hx => by simp [hf, hx]
  have hSf : S = ∑ x, f x * L x := by
    rw [hS, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ U)]
    have h0 : ∑ x ∈ univ.filter (fun x => x ∉ U), f x * L x = 0 :=
      sum_eq_zero fun x hx => by rw [mem_filter] at hx; simp [hf, hx.2]
    rw [h0, add_zero]
    have hfu : univ.filter (fun x => x ∈ U) = U := by ext x; simp
    rw [hfu]
    exact sum_congr rfl fun x hx => by simp [hf, hx, sq]
  have hswap : ∑ x, f x * L x = ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      ∑ z, (Bf r * Xp r) v z * (∑ x, (Bf r * Xl r) x z * f x) := by
    simp only [hL, hent]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    refine sum_congr rfl fun x _ => ?_
    ring
  have hcs := rd_cs2 (range K) (fun k => M.recs k) (fun _ r => M.recordProb r * M.ε) hw
    (fun _ r z => (Bf r * Xp r) v z) (fun _ r z => ∑ x, (Bf r * Xl r) x z * f x)
  rw [← hswap, ← hSf] at hcs
  have hX0 : 0 ≤ ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      ∑ z, ((Bf r * Xp r) v z) ^ 2 :=
    sum_nonneg fun k hk => sum_nonneg fun r hr => mul_nonneg (hw k hk r hr)
      (sum_nonneg fun z _ => sq_nonneg _)
  have hY0 : 0 ≤ ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      ∑ z, (∑ x, (Bf r * Xl r) x z * f x) ^ 2 :=
    sum_nonneg fun k hk => sum_nonneg fun r hr => mul_nonneg (hw k hk r hr)
      (sum_nonneg fun z _ => sq_nonneg _)
  have hYf := hY f hfU
  rw [hfsq] at hYf
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => sq_nonneg _
  have hXX : 0 ≤ X := hX0.trans hX
  have h2 : S ^ 2 ≤ X * (C14 * S) :=
    hcs.trans (mul_le_mul hX hYf hY0 hXX)
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : S * S ≤ (C14 * X) * S := by nlinarith
    exact le_of_mul_le_mul_right this hpos

end large

/-! ## §I. The proposed split of ROW-DISC: three sub-statements and the sorry-free reduction

**Plan v2 (round-2 planner):** `RdC13Stmt` is proved (`rd_c13`, §L); `RdC14Stmt` and
`RdRestStmt` are frozen here and split further in §N (report §14). Originally proposed by the
round-1 prover for the split of report §11.5. Each is a
statement on the concrete objects of §§C–G, with constants fixed before every input (P16 rule 1):
* `RdC13Stmt` — clocks.md (C13), discrete and summed over the records: the large-source factor
  `Σ_{k≤j} E[ε‖(B_kR^{l,+}_k)(v,·)‖²] ≤ C(𝖳_{j+1}V')(v) + C_n/(j+1)` (pathwise in the source; from
  (C10), `c11`, `c12_act`, `intW_sq_le`, the kernel `√(rs)/(r+s)`, `SCClock.riemann_exp`);
* `RdC14Stmt` — clocks.md (C14): `Σ_{k≤j} E[ε‖(B_kR^l_k)ᵀf‖²] ≤ C‖f‖²` for `f` supported in `𝓑_1`,
  for all large grids (from `covsum_row`, `mrow_allLen`, `intW_sq_le`, `row_disc_c9` with `R^s = 0`,
  `riemann_rpow`);
* `RdRestStmt` — clocks.md (C15)–(C16) with `dyadic_cs`: the rest has squared row norm on `U` at
  most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x) + C_n/(j+1)`.
`row_disc_of_split` proves `RowDiscStmt d` from them (and `c12_GT` for `𝖳 ≥ 0`). -/

section reduce

/-- **(C13), discrete** (proposed sub-node; clocks.md (C13) "`∫_0^δ‖(B_tR_t^{l,+})(v,·)‖² dt ≤
C(TV')(v)`. This holds pathwise, also using the positive majorant. Apply (C12) to each column and
(C11) to the rows. Time integration uses the kernel `√(rs)/(r+s)` on dyadic scales"). -/
def RdC13Stmt (d : ℕ) (α δ Cq A M' C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) →
      (∀ x ∈ T, 0 < b x) → ∀ v ∈ T,
        ∃ Cn : ℝ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
          ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
            (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε *
              ∑ z, ((rdBm G T b α δ j r * rdRlp G T b α δ d A M' j r) v z) ^ 2 ≤
            C * TV' G d α δ Cq A M' (j + 1) v + Cn / ((j : ℝ) + 1)

/-- **(C14), discrete** (proposed sub-node; clocks.md (C14) "`∫_0^δ E‖(B_tR_t^l)ᵀf‖² dt ≤
C‖f‖²`, `supp f ⊆ 𝓑`"), for all grids beyond an instance threshold. -/
def RdC14Stmt (d : ℕ) (α δ C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
      (∀ x ∈ T, 0 < b x) →
        ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ f : V → ℝ,
          (∀ x, x ∉ ballX P (SCGreen.barePath P u) 1 → f x = 0) →
          ∑ k ∈ range (j + 1), ∑ r ∈ (rdM P.GS T b δ j).recs k,
            (rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
              ∑ z, (∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r) x z * f x) ^ 2 ≤
            C * ∑ x, f x ^ 2

/-- **The rest, (C15)–(C16)** (proposed sub-node; clocks.md §5 "For the rest expand both prefix
series … the total squared norm of the remaining entries of row `v` on a target set
`U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"). -/
def RdRestStmt (d : ℕ) (α δ A M' C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
      (∀ x ∈ T, 0 < b x) →
        ∀ v ∈ ballX P (SCGreen.barePath P u) 1, v ∈ T →
          ∀ U ⊆ (ballX P (SCGreen.barePath P u) 1).erase v,
            ∃ Cn : ℝ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
              ∑ x ∈ U, rdRest P.GS T b α δ d A M' j v x ^ 2 ≤
                C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
                  ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d
                    (10 * 2 ^ k) v x +
                Cn / ((j : ℝ) + 1)

theorem rd_greenLe_nonneg {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d h : ℕ) (x y : V) : 0 ≤ SCGreen.greenLe H d h x y := by
  unfold SCGreen.greenLe
  exact sum_nonneg fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _

/-- **The reduction of ROW-DISC to the split** (sorry-free): `RowDiscStmt d` follows from one
admissible parameter tuple at which the `V'` properties (from `c11`), `RdC13Stmt`, `RdC14Stmt` and
`RdRestStmt` hold; the constant is `C = 3 C₁₄ C₁₃ + 3 C_R`. The proof: `rd_split_inst` (the discrete
(C9) at the model, `rd_model_c9`, and `N = Y_0`, `rd_lhs`), `rd_large_bound` (testing against a
vector), and the absorption of the finitely many coarse grids into `C_n/(j+1)`. -/
theorem row_disc_of_split {d : ℕ} (_hd : 2 ≤ d) (H_c12_GT : C12GTStmt d)
    (hsplit : ∃ α δ Cq A M' C13 C14 CR : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ Cq ∧
      0 < A ∧ 0 < M' ∧ 0 ≤ C13 ∧ 0 ≤ C14 ∧ 0 ≤ CR ∧
      (∃ CJ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
          (∀ x, 0 ≤ V'fun G d A M' x) ∧ PotLe G d (V'fun G d A M') CJ) ∧
      ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M') ∧
      RdC13Stmt d α δ Cq A M' C13 ∧ RdC14Stmt d α δ C14 ∧ RdRestStmt d α δ A M' CR) :
    RowDiscStmt d := by
  obtain ⟨α, δ, Cq, A, M', C13, C14, CR, hα0, hα1, hδ0, hδ1, hCq, hA, hM', hC13, hC14, hCR,
    hV', hVcyc, H13, H14, HR⟩ := hsplit
  refine ⟨α, δ, Cq, A, M', 3 * (C14 * C13) + 3 * CR, hα0, hα1, hδ0, hδ1, hCq, hA, hM',
    by positivity, hV', hVcyc, ?_⟩
  intro V _ _ P t u hlive T b hmod hbT v hv U hU
  obtain ⟨CT, -, hTj⟩ := H_c12_GT hα0 hα1 hδ0 hδ1 hCq
  obtain ⟨CJ, hCJ⟩ := hV'
  have hdeg : ∀ w, P.GS.degree w ≤ d + 1 := fun w => P.GS_degree_le w
  have hb0 : ∀ w, 0 ≤ b w := fun w => (hmod.2 w).1
  have hbl : ∀ w, b w ≤ lamc d := fun w => (hmod.2 w).2
  have hTV : ∀ j : ℕ, 0 ≤ TV' P.GS d α δ Cq A M' (j + 1) v := fun j =>
    sum_nonneg fun y _ => mul_nonneg ((hTj V P.GS hdeg (j + 1) (Nat.succ_pos j)).1 v y)
      ((hCJ V P.GS hdeg).1 y)
  have hGr : 0 ≤ ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
      ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x :=
    sum_nonneg fun k _ => mul_nonneg (by positivity)
      (sum_nonneg fun x _ => rd_greenLe_nonneg _ d _ v x)
  have hvU : v ∉ U := fun h => by simpa using hU h
  by_cases hvT : v ∉ T
  · refine ⟨0, fun j => ?_⟩
    have h0 : ∑ x ∈ U, ncov P.GS b T v x ^ 2 = 0 :=
      sum_eq_zero fun x _ => by unfold ncov; rw [if_neg (fun h => hvT h.1)]; norm_num
    rw [h0, zero_div, add_zero]
    have := hTV j
    positivity
  push Not at hvT
  -- the four instance-level inputs
  obtain ⟨Cs, hCs, hsp⟩ := rd_split_inst (G := P.GS) (α := α) (d := d) (A := A) (M' := M')
    hb0 hbl hbT hδ0.le hδ1 hvT U hvU
  obtain ⟨Cn13, j13, h13⟩ := H13 V P.GS hdeg T b hmod.2 hbT v hvT
  obtain ⟨j14, h14⟩ := H14 V P t u hlive T b hmod hbT
  obtain ⟨CnR, jR, hR⟩ := HR V P t u hlive T b hmod hbT v hv hvT U hU
  set L0 := ∑ x ∈ U, ncov P.GS b T v x ^ 2
  have hL0 : 0 ≤ L0 := sum_nonneg fun x _ => sq_nonneg _
  set J1 : ℕ := max (max j13 j14) (max jR (2 * T.card))
  refine ⟨3 * C14 * |Cn13| + 3 * |CnR| + Cs + L0 * J1, fun j => ?_⟩
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hTVj := hTV j
  by_cases hjJ : J1 ≤ j
  · have hj13 : j13 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hjJ
    have hj14 : j14 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hjJ
    have hjR : jR ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hjJ
    have hjT : 2 * T.card ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hjJ
    have hεn : 2 * (T.card : ℝ) * epsJ δ (j + 1) ≤ 1 := by
      have he := (rd_eps_facts hδ0.le j).2.2.1
      have he0 := (rd_eps_facts hδ0.le j).2.1
      have hjT' : 2 * (T.card : ℝ) ≤ (j : ℝ) + 1 := by
        have : (2 * T.card : ℝ) ≤ j := by exact_mod_cast hjT
        linarith
      calc 2 * (T.card : ℝ) * epsJ δ (j + 1) ≤ ((j : ℝ) + 1) * (δ / ((j : ℝ) + 1)) :=
            mul_le_mul hjT' he he0 hj.le
        _ = δ := by field_simp
        _ ≤ 1 := hδ1
    have hS := hsp j hεn
    -- the large-source part
    have hLg := rd_large_bound (rdM_valid (G := P.GS) (T := T) hb0 hδ0.le j) (j + 1)
      (rdBm P.GS T b α δ j) (rdRlp P.GS T b α δ d A M' j) (rdRl P.GS T b α δ j) v U hC14
      (h13 j hj13) (fun f hf => h14 j hj14 f (fun x hx => hf x (fun hxU => hx
        (mem_of_mem_erase (hU hxU)))))
    have hLg' : ∑ x ∈ U, rdLLp P.GS T b α δ d A M' j v x ^ 2 ≤
        C14 * C13 * TV' P.GS d α δ Cq A M' (j + 1) v + C14 * |Cn13| / ((j : ℝ) + 1) := by
      refine hLg.trans ?_
      have : Cn13 / ((j : ℝ) + 1) ≤ |Cn13| / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_right (le_abs_self _) hj.le
      calc C14 * (C13 * TV' P.GS d α δ Cq A M' (j + 1) v + Cn13 / ((j : ℝ) + 1))
          ≤ C14 * (C13 * TV' P.GS d α δ Cq A M' (j + 1) v + |Cn13| / ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hC14
        _ = _ := by ring
    have hRt := hR j hjR
    have hRt' : CnR / ((j : ℝ) + 1) ≤ |CnR| / ((j : ℝ) + 1) :=
      div_le_div_of_nonneg_right (le_abs_self _) hj.le
    have hL0J : 0 ≤ L0 * J1 / ((j : ℝ) + 1) := by positivity
    have e : (3 * C14 * |Cn13| + 3 * |CnR| + Cs + L0 * J1) / ((j : ℝ) + 1) =
        3 * (C14 * |Cn13| / ((j : ℝ) + 1)) + 3 * (|CnR| / ((j : ℝ) + 1)) + Cs / ((j : ℝ) + 1) +
          L0 * J1 / ((j : ℝ) + 1) := by
      field_simp
    rw [e]
    have hx1 := mul_nonneg hCR hTVj
    have hx2 := mul_nonneg (mul_nonneg hC14 hC13) hGr
    have hRt2 : ∑ x ∈ U, rdRest P.GS T b α δ d A M' j v x ^ 2 ≤
        CR * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x +
        |CnR| / ((j : ℝ) + 1) := hRt.trans (by linarith)
    have hS' : L0 ≤ 3 * ∑ x ∈ U, rdLLp P.GS T b α δ d A M' j v x ^ 2 +
        3 * ∑ x ∈ U, rdRest P.GS T b α δ d A M' j v x ^ 2 + Cs / ((j : ℝ) + 1) := hS
    linarith
  · push Not at hjJ
    have hjJ' : (j : ℝ) + 1 ≤ (J1 : ℝ) := by exact_mod_cast hjJ
    have h1 : L0 ≤ (3 * C14 * |Cn13| + 3 * |CnR| + Cs + L0 * J1) / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ hj]
      have : L0 * ((j : ℝ) + 1) ≤ L0 * J1 := mul_le_mul_of_nonneg_left hjJ' hL0
      have h2 : 0 ≤ 3 * C14 * |Cn13| + 3 * |CnR| + Cs := by positivity
      linarith
    have h3 : 0 ≤ (3 * (C14 * C13) + 3 * CR) * TV' P.GS d α δ Cq A M' (j + 1) v := by positivity
    have h4 : 0 ≤ (3 * (C14 * C13) + 3 * CR) *
        ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x := by
      positivity
    linarith

end reduce


/-! ## §K. The (C10) layer: per-path bounds at the posterior (clocks.md (C10) "a path to `z` of
length `m>0` has the following upper bounds up to a constant, where `W` is `d^{-m}` times the
product of `d p_j` over interior cavity sites only: `R_t`: `√a_z W`, `A_t`: `a_z W` … Indeed,
available occupancies are comparable to their activities on this time interval")

Shared infrastructure for the three open sub-statements (proved, sorry-free). -/

section c10

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rd_Zw_mono {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {S R : Finset V} (h : S ⊆ R) :
    SCClock.Zw G c S ≤ SCClock.Zw G c R := by
  unfold SCClock.Zw
  refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) (fun J _ _ => prod_nonneg fun v _ => hc v)
  rw [SCClock.mem_indepSets] at hJ ⊢
  exact ⟨hJ.1.trans h, hJ.2⟩

theorem rd_Zw_erase_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam)
    (R : Finset V) (u : V) : SCClock.Zw G c R ≤ (1 + lam) * SCClock.Zw G c (R.erase u) := by
  have hlam : 0 ≤ lam := (hc u).trans (hcl u)
  have hZ0 : 0 ≤ SCClock.Zw G c (R.erase u) := (SCClock.Zw_pos hc _).le
  by_cases hu : u ∈ R
  · rw [SCClock.Zw_delete (G := G) c hu]
    have h1 : SCClock.Zw G c (delN G R u) ≤ SCClock.Zw G c (R.erase u) :=
      rd_Zw_mono G hc (filter_subset _ _)
    have h2 : c u * SCClock.Zw G c (delN G R u) ≤ lam * SCClock.Zw G c (R.erase u) :=
      mul_le_mul (hcl u) h1 (SCClock.Zw_pos hc _).le hlam
    linarith
  · rw [erase_eq_of_notMem hu]
    have h0 := (SCClock.Zw_pos (G := G) hc R).le
    nlinarith [mul_nonneg hlam h0]

theorem rd_Zw_sdiff_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam)
    (R F : Finset V) : SCClock.Zw G c R ≤ (1 + lam) ^ F.card * SCClock.Zw G c (R \ F) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [card_insert_of_notMem ha, pow_succ]
    have e : R \ insert a F = (R \ F).erase a := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [e]
    have h1 := rd_Zw_erase_le G hc hcl (R \ F) a
    have hp : 0 ≤ (1 + lam) ^ F.card := by
      have : 0 ≤ lam := (hc a).trans (hcl a)
      positivity
    calc SCClock.Zw G c R ≤ (1 + lam) ^ F.card * SCClock.Zw G c (R \ F) := ih
      _ ≤ (1 + lam) ^ F.card * ((1 + lam) * SCClock.Zw G c ((R \ F).erase a)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = _ := by ring

/-- **Vacancy lower bound** (clocks.md §5 "the vacancy lower bound"): on a graph of maximum degree
`≤ d+1` with activities in `[0, λ]`, `Z_S ≤ ((1+λ)^{d+1} + λ) Z_{S−N[z]}`. -/
theorem rd_vac_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    {lam : ℝ} (hcl : ∀ v, c v ≤ lam) {S : Finset V} {z : V} (hz : z ∈ S) :
    SCClock.Zw G c S ≤ ((1 + lam) ^ (d + 1) + lam) * SCClock.Zw G c (delN G S z) := by
  have hlam : 0 ≤ lam := (hc z).trans (hcl z)
  rw [SCClock.Zw_delete (G := G) c hz]
  have e : delN G S z = (S.erase z) \ G.neighborFinset z := by
    ext y; simp [delN, mem_sdiff, mem_neighborFinset]
  have h1 := rd_Zw_sdiff_le G hc hcl (S.erase z) (G.neighborFinset z)
  rw [← e] at h1
  have hcard : (1 + lam) ^ (G.neighborFinset z).card ≤ (1 + lam) ^ (d + 1) := by
    apply pow_le_pow_right₀ (by linarith)
    rw [card_neighborFinset_eq_degree]; exact hdeg z
  have hZ0 : 0 ≤ SCClock.Zw G c (delN G S z) := (SCClock.Zw_pos hc _).le
  have h2 : c z * SCClock.Zw G c (delN G S z) ≤ lam * SCClock.Zw G c (delN G S z) :=
    mul_le_mul_of_nonneg_right (hcl z) hZ0
  have h3 : (1 + lam) ^ (G.neighborFinset z).card * SCClock.Zw G c (delN G S z) ≤
      (1 + lam) ^ (d + 1) * SCClock.Zw G c (delN G S z) := mul_le_mul_of_nonneg_right hcard hZ0
  linarith

/-- The occupancy is comparable to the activity: `p(z) ≥ c_z / ((1+λ)^{d+1} + λ)`. -/
theorem rd_occ_lower {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    {lam : ℝ} (hcl : ∀ v, c v ≤ lam) {S : Finset V} {z : V} (hz : z ∈ S) :
    c z / ((1 + lam) ^ (d + 1) + lam) ≤ SCClock.hcOcc G c S z := by
  have hlam : 0 ≤ lam := (hc z).trans (hcl z)
  rw [SCClock.hcOcc_eq (G := G) hc hz]
  have hK : 0 < (1 + lam) ^ (d + 1) + lam := by positivity
  have hZ := SCClock.Zw_pos (G := G) hc S
  rw [div_le_div_iff₀ hK hZ]
  have := rd_vac_le G hdeg hc hcl hz
  have := mul_le_mul_of_nonneg_left this (hc z)
  nlinarith

/-- Descent-path nodes: sets shrink inside the root set, each node's vertex lies in its set, the
empty path only from the target, and the last node is at the target. -/
theorem rd_path_props {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (v : V) (Γ : List (Finset V × V)), Γ ∈ SCGen.opathsN ord n R v z →
      (∀ q ∈ Γ, q.1 ⊆ R ∧ q.2 ∈ q.1) ∧ (Γ = [] → v = z) ∧
        (∀ h : Γ ≠ [], (Γ.getLast h).2 = z) := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h
    change Γ ∈ (if v = z then [[]] else (SCGen.kids (R.erase v) (ord R v)).flatMap
      (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ))) at h
    by_cases hvz : v = z
    · rw [if_pos hvz, List.mem_singleton] at h
      subst h
      exact ⟨fun q hq => by simp at hq, fun _ => hvz, fun h => absurd rfl h⟩
    · rw [if_neg hvz, List.mem_flatMap] at h
      obtain ⟨p, hp, hΓ⟩ := h
      rw [List.mem_map] at hΓ
      obtain ⟨γ, hγ, rfl⟩ := hΓ
      obtain ⟨h1, h2, h3⟩ := ih p.1 p.2 γ hγ
      have hpk := SCGen.mem_kids hp
      have hpR : p.1 ⊆ R := hpk.1.trans (erase_subset v R)
      have hpp : p.2 ∈ p.1 := by
        refine SCGen.kids_root_mem (fun x hx => ?_) (hord R v).1 hp
        rw [(hord R v).2] at hx
        exact mem_erase.2 ⟨hx.2.1, hx.1⟩
      refine ⟨fun q hq => ?_, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hpR, hpp⟩
        · exact ⟨(h1 q hq).1.trans hpR, (h1 q hq).2⟩
      · by_cases hγ0 : γ = []
        · subst hγ0; simp [h2 rfl]
        · rw [List.getLast_cons hγ0]; exact h3 hγ0

theorem rd_occf_congr {c c' : V → ℝ} {S : Finset V} (h : ∀ v ∈ S, c v = c' v) (j : V) :
    SCGen.occf G c S j = SCGen.occf G c' S j := by
  unfold SCGen.occf
  have hZ : SCGen.Zf G c S = SCGen.Zf G c' S := SCClock.Zw_congr (G := G) h
  rw [hZ]
  congr 1
  refine sum_congr rfl fun J hJ => prod_congr rfl fun v hv => h v ?_
  exact (SCClock.mem_indepSets.mp (mem_filter.mp hJ).1).1 hv

theorem rd_intW_congr {d : ℕ} {c c' : V → ℝ} {S : Finset V} (h : ∀ v ∈ S, c v = c' v)
    (Γ : List (Finset V × V)) (hΓ : ∀ q ∈ Γ, q.1 ⊆ S) :
    intW G d c Γ = intW G d c' Γ := by
  unfold intW
  congr 1
  congr 1
  refine List.map_congr_left fun q hq => ?_
  rw [rd_occf_congr G (fun v hv => h v (hΓ q (List.mem_of_mem_dropLast hq) hv))]

theorem rd_prod_map_mul_const {α : Type*} (a : ℝ) (f : α → ℝ) :
    ∀ L : List α, (L.map (fun q => a * f q)).prod = a ^ L.length * (L.map f).prod
  | [] => by simp
  | q :: L => by
    rw [List.map_cons, List.prod_cons, rd_prod_map_mul_const a f L, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    ring

theorem rd_abs_prod_map_neg {α : Type*} (f : α → ℝ) :
    ∀ L : List α, (∀ q ∈ L, 0 ≤ f q) → |(L.map (fun q => -f q)).prod| = (L.map f).prod
  | [], _ => by simp
  | q :: L, h => by
    rw [List.map_cons, List.prod_cons, abs_mul, abs_neg, abs_of_nonneg (h q List.mem_cons_self),
      rd_abs_prod_map_neg f L (fun q' hq' => h q' (List.mem_cons_of_mem q hq')), List.map_cons,
      List.prod_cons]

/-- `|opathW Γ| = d · intW(Γ) · p_last` for a nonempty path (the interior weight omits the last
occupancy). -/
theorem rd_abs_opathW_eq {d : ℕ} (hd : 0 < d) {c : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    (Γ : List (Finset V × V)) (hΓ : Γ ≠ []) :
    |SCGen.opathW G c Γ| =
      (d : ℝ) * intW G d c Γ * SCGen.occf G c (Γ.getLast hΓ).1 (Γ.getLast hΓ).2 := by
  have hocc : ∀ q : Finset V × V, 0 ≤ SCGen.occf G c q.1 q.2 := fun q =>
    (rd_occf_mem G hc q.1 q.2).1
  have hsplit := List.dropLast_append_getLast hΓ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold SCGen.opathW intW
  conv_lhs => rw [← hsplit]
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, abs_mul,
    abs_neg, abs_of_nonneg (hocc _),
    rd_abs_prod_map_neg (fun q : Finset V × V => SCGen.occf G c q.1 q.2) _ (fun q _ => hocc q),
    rd_prod_map_mul_const (d : ℝ) (fun q : Finset V × V => SCGen.occf G c q.1 q.2),
    List.length_dropLast]
  have hlen : 1 ≤ Γ.length := List.length_pos_iff.mpr hΓ
  obtain ⟨m, hm⟩ : ∃ m, Γ.length = m + 1 := ⟨Γ.length - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  set P := (List.map (fun q : Finset V × V => SCGen.occf G c q.1 q.2) Γ.dropLast).prod
  have h1 : (d : ℝ) * (((d : ℝ)⁻¹) ^ m * (d : ℝ)⁻¹ * ((d : ℝ) ^ m * P)) = P := by
    rw [inv_pow]; field_simp
  rw [h1]

end c10


/-! ### (C10) for `A` at the model -/

section c10A

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rd_intW_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] (d : ℕ) {c : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) (Γ : List (Finset V × V)) : 0 ≤ intW G d c Γ := by
  unfold intW
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _) ?_
  refine List.prod_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨q, -, rfl⟩ := hy
  exact mul_nonneg (Nat.cast_nonneg d) (rd_occf_mem G hc q.1 q.2).1

theorem rd_occf_le_act (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    (S : Finset V) (z : V) : SCGen.occf G c S z ≤ c z := by
  by_cases hz : z ∈ S
  · rw [SCGen.occf_self c hz]
    have hS : 0 < SCGen.Zf G c S := SCClock.Zw_pos (G := G) hc S
    have hle : SCGen.Zf G c (delN G S z) ≤ SCGen.Zf G c S := rd_Zw_mono G hc SCGen.delN_subset
    rw [mul_div_assoc]
    calc c z * (SCGen.Zf G c (delN G S z) / SCGen.Zf G c S) ≤ c z * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hS).2 hle) (hc z)
      _ = c z := mul_one _
  · rw [SCGen.occf_of_notMem c hz]; exact hc z

theorem rd_list_abs_sum_le_sum {α : Type*} (f g : α → ℝ) :
    ∀ L : List α, (∀ a ∈ L, |f a| ≤ g a) → |(L.map f).sum| ≤ (L.map g).sum
  | [], _ => by simp
  | a :: L, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
      (rd_list_abs_sum_le_sum f g L (fun b hb => h b (List.mem_cons_of_mem a hb))))

theorem rd_list_sum_map_mul_right {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ L : List α, (L.map f).sum * c = (L.map (fun a => f a * c)).sum
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul,
      rd_list_sum_map_mul_right f c L]

theorem rd_list_sum_map_mul_left {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ L : List α, c * (L.map f).sum = (L.map (fun a => c * f a)).sum
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add,
      rd_list_sum_map_mul_left f c L]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The posterior activities of the model are the discounted activities `b e^{-t_k}` on `T`. -/
theorem rd_actK_eq (hδ : 0 ≤ δ) (j k : ℕ) {v : V} (hv : v ∈ T) :
    (rdM G T b δ j).actK k v = bDisc b (SCClock.gridT (rdM G T b δ j).ε k) v := by
  have hε1 : (rdM G T b δ j).ε < 1 := (rd_eps_facts hδ j).2.2.2
  rw [SCClock.ClockData.actK_eq_exp hε1, if_pos (show v ∈ (rdM G T b δ j).B from hv)]
  unfold bDisc
  change rdA T b v * _ = _
  unfold rdA; rw [if_pos hv]

/-- At an available site the posterior occupancy is `0` (impossible record) or the hard-core
occupancy `occf` on the available graph. -/
theorem rd_postMean_avail {M : SCClock.ClockData V} (hM : M.Valid) (A : Finset V) (k : ℕ)
    {z : V} (hz : z ∈ M.avail A) :
    M.postMean A k z = 0 ∨ M.postMean A k z = SCGen.occf M.G (M.actK k) (M.avail A) z := by
  by_cases hA : A ∈ indepSets M.G M.S
  · right
    have hzA : z ∉ A := (SCClock.ClockData.mem_avail.mp hz).2.1
    unfold SCClock.ClockData.postMean
    rw [SCClock.ClockData.postE_eq_hcE hM hA k, SCGen.occf_eq_hcOcc]
    unfold SCClock.hcOcc
    congr 1
    funext J
    unfold SCClock.occ
    simp [mem_union, hzA]
  · left
    unfold SCClock.ClockData.postMean SCClock.ClockData.postE
    exact sum_eq_zero fun I _ => by rw [rd_postLaw_eq_zero hA k I, zero_mul]

/-- The (C10) constant for `A`: `C_A = max 1 (d λ K)`, `λ = max 1 λ_c`,
`K = (1+λ)^{d+1} + λ`. -/
def rdCA (d : ℕ) : ℝ :=
  max 1 ((d : ℝ) * max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)))

theorem one_le_rdCA (d : ℕ) : 1 ≤ rdCA d := le_max_left _ _

/-- **(C10) for `A`** at the model (clocks.md (C10), column `A_t`: `a_z W` for `m > 0`, `1` for
`m = 0`): `|A_r(x,z)| ≤ C_A Σ_{Γ : x → z, |Γ| ≤ cutL} intW(Γ)` at the discounted activities
`b e^{-t_k}`, `k = |r| ≤ j`. -/
theorem rd_A_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) (α : ℝ) (j : ℕ) (r : List (Finset V)) (x z : V) :
    |rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) ord α δ j) r x z| ≤
      rdCA d * (((SCGen.opaths ord ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter
        (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length)).map
          (intW G d (bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length)))).sum := by
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  set A := SCClock.annSet r
  set k := r.length
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  set lam : ℝ := max 1 (lamc d)
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hcl : ∀ v, c v ≤ lam := by
    intro v
    have h1ε : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
    have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
    have ha : M.a v ≤ lam := rd_amax (fun w => (hb w).2) v
    change M.actK k v ≤ lam
    unfold SCClock.ClockData.actK
    split_ifs
    · calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (hM.a_nonneg v)
        _ ≤ lam := by rw [mul_one]; exact ha
    · exact ha
  set Kv : ℝ := (1 + lam) ^ (d + 1) + lam
  have hKv : 0 < Kv := by positivity
  set L := (SCGen.opaths ord S x z).filter (fun Γ => Γ.length ≤ cutL α δ (j + 1) k)
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hRHS : 0 ≤ rdCA d * (L.map W).sum := mul_nonneg (by linarith [one_le_rdCA d])
    (List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact rd_intW_nonneg d hbd Γ)
  unfold rdAf rdD
  rw [Matrix.mul_diagonal]
  unfold rdRs
  by_cases hcnd : k < j + 1 ∧ x ∈ S ∧ z ∈ M.B
  · rw [if_pos hcnd, if_pos hcnd.2.2]
    set p := M.postMean A k z
    have hp0 : 0 ≤ p := (row_disc_postMean_mem hM A k z).1
    -- paths to `z` stay in `S`; if `z ∉ S` the list is empty
    have hprops : ∀ Γ ∈ L, (∀ q ∈ Γ, q.1 ⊆ S ∧ q.2 ∈ q.1) ∧ (Γ = [] → x = z) ∧
        (∀ h : Γ ≠ [], (Γ.getLast h).2 = z) := fun Γ hΓ =>
      rd_path_props G hord z _ S x Γ (List.mem_of_mem_filter hΓ)
    by_cases hzS : z ∈ S
    · rcases rd_postMean_avail hM A k hzS with hpz | hpz
      · rw [show p = 0 from hpz]; simp [hRHS]
      · by_cases hpp : p = 0
        · rw [hpp]; simp [hRHS]
        have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpp)
        have hpocc : p = SCGen.occf G c S z := hpz
        have hplow : c z / Kv ≤ p := by
          rw [hpocc, SCGen.occf_eq_hcOcc]; exact rd_occ_lower G hdeg hc0 hcl hzS
        have hczp : c z ≤ Kv * p := by rw [div_le_iff₀ hKv] at hplow; linarith
        have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
        have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
        have hax0 : 0 ≤ M.a x := hM.a_nonneg x
        have haz0 : 0 ≤ M.a z := hM.a_nonneg z
        have hazl : M.a z ≤ lam := rd_amax (fun w => (hb w).2) z
        have hcxa : c x ≤ M.a x := by
          have h1ε : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
          have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
          change M.actK k x ≤ M.a x
          unfold SCClock.ClockData.actK
          split_ifs
          · calc M.a x * (1 - M.ε) ^ k ≤ M.a x * 1 := mul_le_mul_of_nonneg_left hpow hax0
              _ = M.a x := mul_one _
          · exact le_rfl
        have hocx := rd_occf_mem G hc0 S x
        have hvarf : |SCGen.varf G c S x| ≤ M.a x := by
          unfold SCGen.varf
          rw [abs_of_nonneg (mul_nonneg hocx.1 (by linarith [hocx.2]))]
          calc SCGen.occf G c S x * (1 - SCGen.occf G c S x) ≤ SCGen.occf G c S x * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [hocx.1]) hocx.1
            _ ≤ c x := by rw [mul_one]; exact rd_occf_le_act G hc0 S x
            _ ≤ M.a x := hcxa
        set κ0 := SCGen.varf G c S x * M.a z / (M.a x * p)
        have hE : SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p) *
            (M.a z / Real.sqrt p) = (L.map (fun Γ => SCGen.opathW G c Γ * κ0)).sum := by
          rw [← rd_list_sum_map_mul_right, div_mul_div_comm, mul_assoc (M.a x), hsq]
          simp only [κ0]; ring
        have hcW : ∀ Γ ∈ L, intW G d c Γ = W Γ := by
          intro Γ hΓ
          refine rd_intW_congr G (S := S) (fun v hv => ?_) Γ (fun q hq => ((hprops Γ hΓ).1 q hq).1)
          have hvT : v ∈ T := (SCClock.ClockData.mem_avail.mp hv).1
          exact rd_actK_eq hδ j k hvT
        have hterm : ∀ Γ ∈ L, |SCGen.opathW G c Γ * κ0| ≤ rdCA d * W Γ := by
          intro Γ hΓ
          have hW0 : 0 ≤ W Γ := rd_intW_nonneg d hbd Γ
          rcases hax0.eq_or_lt with hx0 | haxp
          · have : κ0 = 0 := by simp only [κ0, ← hx0, zero_mul, div_zero]
            rw [this, mul_zero, abs_zero]; exact mul_nonneg (by linarith [one_le_rdCA d]) hW0
          have hκ : |κ0| ≤ M.a z / p := by
            simp only [κ0]
            rw [abs_div, abs_mul, abs_of_nonneg haz0, abs_of_pos (mul_pos haxp hpos),
              div_le_div_iff₀ (mul_pos haxp hpos) hpos]
            have := mul_le_mul_of_nonneg_right hvarf haz0
            nlinarith
          obtain ⟨h1, h2, h3⟩ := hprops Γ hΓ
          by_cases hΓ0 : Γ = []
          · subst hΓ0
            have hxz : x = z := h2 rfl
            subst hxz
            have hW1 : W [] = 1 := by simp [W, intW]
            rw [hW1, mul_one]
            simp only [SCGen.opathW, List.map_nil, List.prod_nil, one_mul]
            have hκ' : |κ0| ≤ 1 := by
              simp only [κ0]
              rw [hpocc] at hpos ⊢
              unfold SCGen.varf
              rw [abs_div, abs_of_pos (mul_pos haxp hpos)]
              rw [div_le_one (mul_pos haxp hpos)]
              rw [abs_mul, abs_mul, abs_of_nonneg hocx.1, abs_of_nonneg haz0,
                abs_of_nonneg (by linarith [hocx.2] : 0 ≤ 1 - SCGen.occf G c S x)]
              have : SCGen.occf G c S x * (1 - SCGen.occf G c S x) * M.a x ≤
                  SCGen.occf G c S x * 1 * M.a x := by
                apply mul_le_mul_of_nonneg_right _ hax0
                exact mul_le_mul_of_nonneg_left (by linarith [hocx.1]) hocx.1
              linarith
            exact hκ'.trans (one_le_rdCA d)
          · have heq := rd_abs_opathW_eq G hd hc0 Γ hΓ0
            have hlast : (Γ.getLast hΓ0).2 = z := h3 hΓ0
            have hocl : SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 ≤ c z := by
              rw [hlast]; exact rd_occf_le_act G hc0 _ z
            have hIW0 : 0 ≤ intW G d c Γ := rd_intW_nonneg d hc0 Γ
            rw [abs_mul, heq, hcW Γ hΓ]
            have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have hA1 : (d : ℝ) * W Γ * SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 ≤
                (d : ℝ) * W Γ * (Kv * p) :=
              mul_le_mul_of_nonneg_left (hocl.trans hczp) (mul_nonneg hdR hW0)
            have hocl0 : 0 ≤ SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 :=
              (rd_occf_mem G hc0 _ _).1
            calc (d : ℝ) * W Γ * SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 * |κ0|
                ≤ (d : ℝ) * W Γ * (Kv * p) * (M.a z / p) :=
                  mul_le_mul hA1 hκ (abs_nonneg _) (by positivity)
              _ = (d : ℝ) * W Γ * Kv * M.a z := by field_simp
              _ ≤ (d : ℝ) * W Γ * Kv * lam :=
                  mul_le_mul_of_nonneg_left hazl (by positivity)
              _ = ((d : ℝ) * lam * Kv) * W Γ := by ring
              _ ≤ rdCA d * W Γ := mul_le_mul_of_nonneg_right (le_max_right _ _) hW0
        calc _ = |(L.map (fun Γ => SCGen.opathW G c Γ * κ0)).sum| := by rw [← hE]; rfl
          _ ≤ (L.map (fun Γ => rdCA d * W Γ)).sum := rd_list_abs_sum_le_sum _ _ L hterm
          _ = rdCA d * (L.map W).sum := by rw [← rd_list_sum_map_mul_left]
    · -- no path reaches `z` from inside `S`
      have hL : L = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun Γ hΓ => ?_
        obtain ⟨h1, h2, h3⟩ := hprops Γ hΓ
        by_cases hΓ0 : Γ = []
        · exact hzS (h2 hΓ0 ▸ hcnd.2.1)
        · exact hzS ((h1 _ (List.getLast_mem hΓ0)).1 (h3 hΓ0 ▸ (h1 _ (List.getLast_mem hΓ0)).2))
      have : (L.map (SCGen.opathW G c)).sum = 0 := by rw [hL]; rfl
      change |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum /
        (M.a x * Real.sqrt p) * (M.a z / Real.sqrt p)| ≤ _
      rw [this]; simp [hRHS]
  · rw [if_neg hcnd]; simp [hRHS]

/-- The (C10) constant for `R`: `C_R = d √(λ K)`. -/
def rdCR (d : ℕ) : ℝ :=
  (d : ℝ) * Real.sqrt (max 1 (lamc d) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d)))

theorem rdCR_nonneg (d : ℕ) : 0 ≤ rdCR d := mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _)

/-- **(C10) for `R`** at the model (clocks.md (C10), column `R_t`: `√a_z W` for `m > 0`), for any
family of nonempty ordered paths `x → z` (a filter `P` excluding the empty path): the corresponding
part of `R_r(x,z) = C_r(x,z)/(a_x√p_r(z))` is at most `C_R Σ intW` at the discounted activities. -/
theorem rd_R_paths_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) (j : ℕ) (r : List (Finset V)) (x z : V)
    (P : List (Finset V × V) → Prop) [DecidablePred P] (hP : ¬ P []) :
    |SCGen.varf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r)) x *
        (((SCGen.opaths ord ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter P).map
          (SCGen.opathW G ((rdM G T b δ j).actK r.length))).sum /
        ((rdM G T b δ j).a x *
          Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z))| ≤
      rdCR d * (((SCGen.opaths ord ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter P).map
        (intW G d (bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length)))).sum := by
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  set A := SCClock.annSet r
  set k := r.length
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  set lam : ℝ := max 1 (lamc d)
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have h1ε : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
  have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
  have hca : ∀ v, c v ≤ M.a v := by
    intro v
    change M.actK k v ≤ M.a v
    unfold SCClock.ClockData.actK
    split_ifs
    · calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (hM.a_nonneg v)
        _ = M.a v := mul_one _
    · exact le_rfl
  have hcl : ∀ v, c v ≤ lam := fun v => (hca v).trans (rd_amax (fun w => (hb w).2) v)
  set Kv : ℝ := (1 + lam) ^ (d + 1) + lam
  have hKv : 0 < Kv := by positivity
  set L := (SCGen.opaths ord S x z).filter P
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hRHS : 0 ≤ rdCR d * (L.map W).sum := mul_nonneg (rdCR_nonneg d)
    (List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact rd_intW_nonneg d hbd Γ)
  have hprops : ∀ Γ ∈ L, (∀ q ∈ Γ, q.1 ⊆ S ∧ q.2 ∈ q.1) ∧ (Γ = [] → x = z) ∧
      (∀ h : Γ ≠ [], (Γ.getLast h).2 = z) := fun Γ hΓ =>
    rd_path_props G hord z _ S x Γ (List.mem_of_mem_filter hΓ)
  have hne : ∀ Γ ∈ L, Γ ≠ [] := fun Γ hΓ h => by
    subst h; exact hP (by simpa using (List.mem_filter.mp hΓ).2)
  set p := M.postMean A k z
  have hp0 : 0 ≤ p := (row_disc_postMean_mem hM A k z).1
  by_cases hzS : z ∈ S
  swap
  · have hL : L = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun Γ hΓ => ?_
      obtain ⟨h1, -, h3⟩ := hprops Γ hΓ
      have hΓ0 := hne Γ hΓ
      exact hzS ((h1 _ (List.getLast_mem hΓ0)).1 (h3 hΓ0 ▸ (h1 _ (List.getLast_mem hΓ0)).2))
    have : (L.map (SCGen.opathW G c)).sum = 0 := by rw [hL]; rfl
    change |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p)| ≤ _
    rw [this]; simp [hRHS]
  rcases rd_postMean_avail hM A k hzS with hpz | hpz
  · change |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p)| ≤ _
    rw [show p = 0 from hpz]; simp [hRHS]
  by_cases hpp : p = 0
  · change |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p)| ≤ _
    rw [hpp]; simp [hRHS]
  have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpp)
  have hpocc : p = SCGen.occf G c S z := hpz
  have hplow : c z / Kv ≤ p := by
    rw [hpocc, SCGen.occf_eq_hcOcc]; exact rd_occ_lower G hdeg hc0 hcl hzS
  have hczp : c z ≤ Kv * p := by rw [div_le_iff₀ hKv] at hplow; linarith
  have hax0 : 0 ≤ M.a x := hM.a_nonneg x
  have hocx := rd_occf_mem G hc0 S x
  have hvarf : |SCGen.varf G c S x| ≤ M.a x := by
    unfold SCGen.varf
    rw [abs_of_nonneg (mul_nonneg hocx.1 (by linarith [hocx.2]))]
    calc SCGen.occf G c S x * (1 - SCGen.occf G c S x) ≤ SCGen.occf G c S x * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hocx.1]) hocx.1
      _ ≤ c x := by rw [mul_one]; exact rd_occf_le_act G hc0 S x
      _ ≤ M.a x := hca x
  have hsqp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
  -- `c_z/√p ≤ √(λK)`
  have hcz : c z / Real.sqrt p ≤ Real.sqrt (lam * Kv) := by
    rw [div_le_iff₀ hsqp, ← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have h1 : c z ^ 2 ≤ c z * (Kv * p) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hczp (hc0 z)
    have h2 : c z * (Kv * p) ≤ lam * Kv * p := by
      have := mul_le_mul_of_nonneg_right (hcl z) (le_of_lt (mul_pos hKv hpos))
      nlinarith
    linarith
  set κ0 := SCGen.varf G c S x / (M.a x * Real.sqrt p)
  have hE : SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p) =
      (L.map (fun Γ => SCGen.opathW G c Γ * κ0)).sum := by
    rw [← rd_list_sum_map_mul_right]; simp only [κ0]; ring
  have hcW : ∀ Γ ∈ L, intW G d c Γ = W Γ := by
    intro Γ hΓ
    refine rd_intW_congr G (S := S) (fun v hv => ?_) Γ (fun q hq => ((hprops Γ hΓ).1 q hq).1)
    have hvT : v ∈ T := (SCClock.ClockData.mem_avail.mp hv).1
    exact rd_actK_eq hδ j k hvT
  have hterm : ∀ Γ ∈ L, |SCGen.opathW G c Γ * κ0| ≤ rdCR d * W Γ := by
    intro Γ hΓ
    have hW0 : 0 ≤ W Γ := rd_intW_nonneg d hbd Γ
    rcases hax0.eq_or_lt with hx0 | haxp
    · have : κ0 = 0 := by simp only [κ0, ← hx0, zero_mul, div_zero]
      rw [this, mul_zero, abs_zero]; exact mul_nonneg (rdCR_nonneg d) hW0
    have hκ : |κ0| ≤ 1 / Real.sqrt p := by
      simp only [κ0]
      rw [abs_div, abs_of_pos (mul_pos haxp hsqp), div_le_div_iff₀ (mul_pos haxp hsqp) hsqp]
      nlinarith
    obtain ⟨-, -, h3⟩ := hprops Γ hΓ
    have hΓ0 := hne Γ hΓ
    have heq := rd_abs_opathW_eq G hd hc0 Γ hΓ0
    have hocl : SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 ≤ c z := by
      rw [h3 hΓ0]; exact rd_occf_le_act G hc0 _ z
    rw [abs_mul, heq, hcW Γ hΓ]
    have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hocl0 : 0 ≤ SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 :=
      (rd_occf_mem G hc0 _ _).1
    calc (d : ℝ) * W Γ * SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 * |κ0|
        ≤ (d : ℝ) * W Γ * c z * (1 / Real.sqrt p) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hocl (mul_nonneg hdR hW0)) hκ (abs_nonneg _)
            (mul_nonneg (mul_nonneg hdR hW0) (hc0 z))
      _ = (d : ℝ) * W Γ * (c z / Real.sqrt p) := by ring
      _ ≤ (d : ℝ) * W Γ * Real.sqrt (lam * Kv) :=
          mul_le_mul_of_nonneg_left hcz (mul_nonneg hdR hW0)
      _ = rdCR d * W Γ := by simp only [rdCR, lam, Kv]; ring
  calc _ = |(L.map (fun Γ => SCGen.opathW G c Γ * κ0)).sum| := by rw [← hE]
    _ ≤ (L.map (fun Γ => rdCR d * W Γ)).sum := rd_list_abs_sum_le_sum _ _ L hterm
    _ = rdCR d * (L.map W).sum := by rw [← rd_list_sum_map_mul_left]

end c10A

/-! ## §L. `RdC13Stmt` is proved (clocks.md (C13))

The dyadic kernel and its Schur bound, the grid time sum (`SCClock.riemann_exp`), Minkowski over
dyadic blocks, the ordered-product form of `B_r` and its domination by the majorants `Ã_r`
(`rdAt`), the column bound through `𝖳` (`c12_act`), the action bound of `Ã_r` (`intW_sq_le`), the
rows of `R^{l,+}` (`c11` on large rows), and the assembly `rd_c13`. -/

section c13

/-- The dyadic kernel: `√(2^i 2^{i'})/(2^i + 2^{i'}) ≤ (3/4)^{|i − i'|}`. -/
theorem rd_kernel_le_aux (i m : ℕ) :
    Real.sqrt ((2 : ℝ) ^ i * 2 ^ (i + m)) / ((2 : ℝ) ^ i + 2 ^ (i + m)) ≤ (3 / 4 : ℝ) ^ m := by
  set x : ℝ := (2 : ℝ) ^ i with hx
  set y : ℝ := (2 : ℝ) ^ m with hy
  have hx0 : 0 < x := by positivity
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have e : (2 : ℝ) ^ (i + m) = x * y := by rw [pow_add]
  rw [e]
  have hden : 0 < x + x * y := by positivity
  rw [div_le_iff₀ hden]
  have hr0 : 0 ≤ (3 / 4 : ℝ) ^ m * (x + x * y) := by positivity
  rw [show (3 / 4 : ℝ) ^ m * (x + x * y) = Real.sqrt (((3 / 4 : ℝ) ^ m * (x + x * y)) ^ 2) from
    (Real.sqrt_sq hr0).symm]
  apply Real.sqrt_le_sqrt
  have h32 : (3 / 4 : ℝ) ^ m * y = (3 / 2 : ℝ) ^ m := by rw [hy, ← mul_pow]; norm_num
  have h94 : ((3 / 2 : ℝ) ^ m) ^ 2 = (9 / 4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hy94 : y ≤ (9 / 4 : ℝ) ^ m := by rw [hy]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hq0 : 0 ≤ (3 / 4 : ℝ) ^ m := by positivity
  have h1 : ((3 / 4 : ℝ) ^ m * (x * y)) ^ 2 ≤ ((3 / 4 : ℝ) ^ m * (x + x * y)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hq0
  have h2 : ((3 / 4 : ℝ) ^ m * (x * y)) ^ 2 = x ^ 2 * (9 / 4 : ℝ) ^ m := by
    rw [show (3 / 4 : ℝ) ^ m * (x * y) = x * ((3 / 4 : ℝ) ^ m * y) by ring, h32, mul_pow, h94]
  have h3 : x * (x * y) ≤ x ^ 2 * (9 / 4 : ℝ) ^ m := by
    rw [show x * (x * y) = x ^ 2 * y by ring]
    exact mul_le_mul_of_nonneg_left hy94 (sq_nonneg x)
  linarith

theorem rd_kernel_le (i i' : ℕ) :
    Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') / ((2 : ℝ) ^ i + 2 ^ i') ≤ (3 / 4 : ℝ) ^ (i - i' + (i' - i)) := by
  rcases le_total i i' with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have : i - (i + m) + (i + m - i) = m := by omega
    rw [this]; exact rd_kernel_le_aux i m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have : i' + m - i' + (i' - (i' + m)) = m := by omega
    rw [this, mul_comm ((2 : ℝ) ^ (i' + m)), add_comm ((2 : ℝ) ^ (i' + m))]
    exact rd_kernel_le_aux i' m

theorem rd_geom_le (m : ℕ) : ∑ n ∈ range m, (3 / 4 : ℝ) ^ n ≤ 4 := by
  rw [geom_sum_eq (by norm_num) m]
  have h : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

theorem rd_geom_dist_le (i N : ℕ) :
    ∑ i' ∈ range N, (3 / 4 : ℝ) ^ (i - i' + (i' - i)) ≤ 8 := by
  rw [← sum_filter_add_sum_filter_not (range N) (fun i' => i' ≤ i)]
  have h1 : ∑ i' ∈ (range N).filter (fun i' => i' ≤ i), (3 / 4 : ℝ) ^ (i - i' + (i' - i)) ≤ 4 := by
    calc _ ≤ ∑ i' ∈ range (i + 1), (3 / 4 : ℝ) ^ (i - i') := by
          refine sum_le_sum_of_subset_of_nonneg (fun i' hi' => ?_) (fun _ _ _ => by positivity)
            |>.trans' (le_of_eq (sum_congr rfl fun i' hi' => ?_))
          · rw [mem_filter] at hi'; exact mem_range.mpr (by omega)
          · rw [mem_filter] at hi'; congr 1; omega
      _ = ∑ n ∈ range (i + 1), (3 / 4 : ℝ) ^ n := by
          rw [← sum_range_reflect]
          refine sum_congr rfl fun n hn => ?_
          rw [mem_range] at hn; congr 1; omega
      _ ≤ 4 := rd_geom_le _
  have h2 : ∑ i' ∈ (range N).filter (fun i' => ¬ i' ≤ i), (3 / 4 : ℝ) ^ (i - i' + (i' - i)) ≤ 4 := by
    calc _ ≤ ∑ i' ∈ (range N).filter (fun i' => ¬ i' ≤ i), (3 / 4 : ℝ) ^ (i' - i - 1) := by
          refine sum_le_sum fun i' hi' => ?_
          rw [mem_filter] at hi'
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          omega
      _ ≤ ∑ n ∈ range N, (3 / 4 : ℝ) ^ n := by
          rw [← sum_image (g := fun i' => i' - i - 1) (f := fun n => (3 / 4 : ℝ) ^ n)
            (fun a ha b hb hab => by
              rw [coe_filter] at ha hb
              simp only [Set.mem_ofPred_eq, mem_range] at ha hb
              simp only at hab
              omega)]
          refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
          rw [mem_image] at hn
          obtain ⟨i', hi', rfl⟩ := hn
          rw [mem_filter, mem_range] at hi'
          exact mem_range.mpr (by omega)
      _ ≤ 4 := rd_geom_le _
  linarith

theorem rd_sqrt_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [show (a + b) / 2 = Real.sqrt (((a + b) / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (a - b)]

/-- **Schur bound of the dyadic kernel** (clocks.md (C13) "the kernel `√(rs)/(r+s)` on dyadic
scales, with bounded row and column sums"). -/
theorem rd_schur (N : ℕ) (s : Finset ℕ) (hs : s ⊆ range N) (Vv : ℕ → ℝ) (hV : ∀ i, 0 ≤ Vv i) :
    ∑ i ∈ s, ∑ i' ∈ s, Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') / ((2 : ℝ) ^ i + 2 ^ i') *
      Real.sqrt (Vv i * Vv i') ≤ 8 * ∑ i ∈ s, Vv i := by
  set r : ℕ → ℕ → ℝ := fun i i' => (3 / 4 : ℝ) ^ (i - i' + (i' - i))
  have hr0 : ∀ i i', 0 ≤ r i i' := fun i i' => by positivity
  have hrs : ∀ i i', r i i' = r i' i := fun i i' => by simp only [r]; rw [add_comm]
  have hrow : ∀ i, ∑ i' ∈ s, r i i' ≤ 8 := fun i =>
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hr0 _ _)).trans (rd_geom_dist_le i N)
  have hterm : ∀ i i', Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') / ((2 : ℝ) ^ i + 2 ^ i') *
      Real.sqrt (Vv i * Vv i') ≤ r i i' * (Vv i + Vv i') / 2 := by
    intro i i'
    have hk := rd_kernel_le i i'
    have hk0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') / ((2 : ℝ) ^ i + 2 ^ i') := by positivity
    have hsq := rd_sqrt_mul_le (Vv i) (Vv i') (hV i) (hV i')
    calc _ ≤ r i i' * ((Vv i + Vv i') / 2) :=
          mul_le_mul hk hsq (Real.sqrt_nonneg _) (hr0 i i')
      _ = r i i' * (Vv i + Vv i') / 2 := by ring
  have hsplit : ∑ i ∈ s, ∑ i' ∈ s, r i i' * (Vv i + Vv i') / 2 =
      ∑ i ∈ s, ∑ i' ∈ s, r i i' * Vv i / 2 + ∑ i ∈ s, ∑ i' ∈ s, r i i' * Vv i' / 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i' _ => by ring
  have hA : ∑ i ∈ s, ∑ i' ∈ s, r i i' * Vv i / 2 ≤ ∑ i ∈ s, 8 * Vv i / 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sum_div, ← sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hrow i) (hV i)) (by norm_num)
  have hB : ∑ i ∈ s, ∑ i' ∈ s, r i i' * Vv i' / 2 ≤ ∑ i' ∈ s, 8 * Vv i' / 2 := by
    rw [sum_comm]
    refine sum_le_sum fun i' _ => ?_
    rw [← sum_div, ← sum_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hV i')) (by norm_num)
    calc ∑ i ∈ s, r i i' = ∑ i ∈ s, r i' i := sum_congr rfl fun i _ => hrs i i'
      _ ≤ 8 := hrow i'
  calc _ ≤ ∑ i ∈ s, ∑ i' ∈ s, r i i' * (Vv i + Vv i') / 2 :=
        sum_le_sum fun i _ => sum_le_sum fun i' _ => hterm i i'
    _ ≤ ∑ i ∈ s, 8 * Vv i / 2 + ∑ i' ∈ s, 8 * Vv i' / 2 := by rw [hsplit]; exact add_le_add hA hB
    _ = 8 * ∑ i ∈ s, Vv i := by rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- **Time integration on the grid** (clocks.md (C13) "Time integration uses the kernel"):
`Σ_{k<K} ε (Σ_i e^{-c t_k 2^i/2} a_i)² ≤ Σ_{i,i'} a_i a_{i'} (ε + 2/(c(2^i + 2^{i'})))`,
`t_k = gridT ε k` (`SCClock.riemann_exp`). -/
theorem rd_time_sum {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ) (s : Finset ℕ)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ k ∈ range K, ε * (∑ i ∈ s, Real.exp (-(c * SCClock.gridT ε k * 2 ^ i / 2)) * a i) ^ 2 ≤
      ∑ i ∈ s, ∑ i' ∈ s, a i * a i' * (ε + 2 / (c * (2 ^ i + 2 ^ i'))) := by
  have hexp : ∀ k i i', Real.exp (-(c * SCClock.gridT ε k * 2 ^ i / 2)) *
      Real.exp (-(c * SCClock.gridT ε k * 2 ^ i' / 2)) =
      Real.exp (-((c * (2 ^ i + 2 ^ i') / 2) * SCClock.gridT ε k)) := by
    intro k i i'; rw [← Real.exp_add]; congr 1; ring
  have hk : ∀ k, ε * (∑ i ∈ s, Real.exp (-(c * SCClock.gridT ε k * 2 ^ i / 2)) * a i) ^ 2 =
      ∑ i ∈ s, ∑ i' ∈ s, a i * a i' *
        (ε * Real.exp (-((c * (2 ^ i + 2 ^ i') / 2) * SCClock.gridT ε k))) := by
    intro k
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i' _ => ?_
    rw [← hexp k i i']; ring
  calc ∑ k ∈ range K, ε * (∑ i ∈ s, Real.exp (-(c * SCClock.gridT ε k * 2 ^ i / 2)) * a i) ^ 2
      = ∑ i ∈ s, ∑ i' ∈ s, a i * a i' * ∑ k ∈ range K,
          ε * Real.exp (-((c * (2 ^ i + 2 ^ i') / 2) * SCClock.gridT ε k)) := by
        rw [sum_congr rfl fun k _ => hk k, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i' _ => ?_
        rw [mul_sum]
    _ ≤ ∑ i ∈ s, ∑ i' ∈ s, a i * a i' * (ε + 1 / (c * (2 ^ i + 2 ^ i') / 2)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
        exact mul_le_mul_of_nonneg_left (SCClock.riemann_exp (by positivity) hε0 hε1 K)
          (mul_nonneg (ha i) (ha i'))
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
        congr 2; field_simp

/-- Combined: with `a_i = √(2^i V_i)`, the time-integrated square is at most
`ε (Σ_i a_i)² + (16/c) Σ_i V_i`. -/
theorem rd_time_kernel {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (K N : ℕ)
    (s : Finset ℕ) (hs : s ⊆ range N) (Vv : ℕ → ℝ) (hV : ∀ i, 0 ≤ Vv i) :
    ∑ k ∈ range K, ε * (∑ i ∈ s, Real.exp (-(c * SCClock.gridT ε k * 2 ^ i / 2)) *
      Real.sqrt (2 ^ i * Vv i)) ^ 2 ≤
      ε * (∑ i ∈ s, Real.sqrt (2 ^ i * Vv i)) ^ 2 + 16 / c * ∑ i ∈ s, Vv i := by
  refine (rd_time_sum hc hε0 hε1 K s _ (fun i => Real.sqrt_nonneg _)).trans ?_
  have hsplit : ∀ i i', Real.sqrt (2 ^ i * Vv i) * Real.sqrt (2 ^ i' * Vv i') *
      (ε + 2 / (c * (2 ^ i + 2 ^ i'))) =
      ε * (Real.sqrt (2 ^ i * Vv i) * Real.sqrt (2 ^ i' * Vv i')) +
        2 / c * (Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') / ((2 : ℝ) ^ i + 2 ^ i') *
          Real.sqrt (Vv i * Vv i')) := by
    intro i i'
    have h1 : Real.sqrt (2 ^ i * Vv i) * Real.sqrt (2 ^ i' * Vv i') =
        Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') * Real.sqrt (Vv i * Vv i') := by
      rw [← Real.sqrt_mul (mul_nonneg (by positivity) (hV i)),
        ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [h1]
    have : (0 : ℝ) < 2 ^ i + 2 ^ i' := by positivity
    field_simp
  have hsum : ∑ i ∈ s, ∑ i' ∈ s, Real.sqrt (2 ^ i * Vv i) * Real.sqrt (2 ^ i' * Vv i') *
      (ε + 2 / (c * (2 ^ i + 2 ^ i'))) =
      ε * (∑ i ∈ s, Real.sqrt (2 ^ i * Vv i)) ^ 2 +
        2 / c * ∑ i ∈ s, ∑ i' ∈ s, Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') / ((2 : ℝ) ^ i + 2 ^ i') *
          Real.sqrt (Vv i * Vv i') := by
    rw [sq, sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i' _ => hsplit i i'
  rw [hsum]
  have hsch := rd_schur N s hs Vv hV
  have : 2 / c * ∑ i ∈ s, ∑ i' ∈ s, Real.sqrt ((2 : ℝ) ^ i * 2 ^ i') / ((2 : ℝ) ^ i + 2 ^ i') *
      Real.sqrt (Vv i * Vv i') ≤ 2 / c * (8 * ∑ i ∈ s, Vv i) :=
    mul_le_mul_of_nonneg_left hsch (by positivity)
  linarith [show 2 / c * (8 * ∑ i ∈ s, Vv i) = 16 / c * ∑ i ∈ s, Vv i by ring]


/-- A filtered list sum is dominated by a sum of filtered list sums when every selected element is
selected by some member of the family (nonnegative weights). -/
theorem rd_filter_sum_le_family {α ι : Type*} (h : α → ℝ) (hh : ∀ a, 0 ≤ h a) (P : α → Prop)
    [DecidablePred P] (s : Finset ι) (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)] :
    ∀ L : List α, (∀ a ∈ L, P a → ∃ i ∈ s, Q i a) →
      ((L.filter P).map h).sum ≤ ∑ i ∈ s, ((L.filter (Q i)).map h).sum
  | [], _ => by simp
  | a :: L, hL => by
    have ih := rd_filter_sum_le_family h hh P s Q L (fun b hb => hL b (List.mem_cons_of_mem a hb))
    have e : ∀ i, (((a :: L).filter (Q i)).map h).sum =
        (if Q i a then h a else 0) + ((L.filter (Q i)).map h).sum := by
      intro i; by_cases hq : Q i a <;> simp [hq]
    have e0 : (((a :: L).filter P).map h).sum =
        (if P a then h a else 0) + ((L.filter P).map h).sum := by
      by_cases hp : P a <;> simp [hp]
    rw [e0, sum_congr rfl (fun i _ => e i), sum_add_distrib]
    refine add_le_add ?_ ih
    by_cases hp : P a
    · rw [if_pos hp]
      obtain ⟨i, hi, hq⟩ := hL a List.mem_cons_self hp
      calc h a = (if Q i a then h a else 0) := by rw [if_pos hq]
        _ ≤ ∑ i ∈ s, (if Q i a then h a else 0) :=
          single_le_sum (f := fun i => if Q i a then h a else 0)
            (fun i _ => by split_ifs <;> [exact hh a; exact le_rfl]) hi
    · rw [if_neg hp]
      exact sum_nonneg fun i _ => by split_ifs <;> [exact hh a; exact le_rfl]

/-- Minkowski for finitely many nonnegative vectors: `‖Σ_i P_i‖₂² ≤ (Σ_i ‖P_i‖₂)²`. -/
theorem rd_minkowski {V ι : Type*} [Fintype V] (s : Finset ι) (P : ι → V → ℝ) :
    ∑ z, (∑ i ∈ s, P i z) ^ 2 ≤ (∑ i ∈ s, Real.sqrt (∑ z, P i z ^ 2)) ^ 2 := by
  have h1 : ∑ z, (∑ i ∈ s, P i z) ^ 2 = ∑ i ∈ s, ∑ i' ∈ s, ∑ z, P i z * P i' z := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i' _ => sum_congr rfl fun z _ => mul_comm _ _
  rw [h1, sq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i' _ => ?_
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (P i) (P i')

/-- Descent paths have length below the fuel. -/
theorem rd_opathsN_len {V : Type*} [DecidableEq V] (ord : Finset V → V → List V) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (v : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R v z → Γ.length < n := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h
    change Γ ∈ (if v = z then [[]] else (SCGen.kids (R.erase v) (ord R v)).flatMap
      (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ))) at h
    split_ifs at h
    · rw [List.mem_singleton] at h; subst h; simp
    · rw [List.mem_flatMap] at h
      obtain ⟨p, -, hΓ⟩ := h
      rw [List.mem_map] at hΓ
      obtain ⟨γ, hγ, rfl⟩ := hΓ
      have := ih p.1 p.2 γ hγ
      simp only [List.length_cons]; omega



section c13a

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B_r` as the ordered product over the prefixes of the record (oldest step first). -/
theorem rdB_eq_prod (M : SCClock.ClockData V) (Af : List (Finset V) → Matrix V V ℝ) :
    ∀ r : List (Finset V), rdB M Af r = ((List.range r.length).map
      (fun i => (1 : Matrix V V ℝ) + M.ε • Af (r.drop (r.length - i)))).prod
  | [] => by simp [rdB]
  | N :: r => by
    rw [rdB, rdB_eq_prod M Af r, List.length_cons, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    congr 1
    · congr 1
      refine List.map_congr_left fun i hi => ?_
      have : i < r.length := List.mem_range.mp hi
      rw [show r.length + 1 - i = (r.length - i) + 1 by omega, List.drop_succ_cons]
    · simp

/-- Entrywise domination of `B_r` by the product of nonnegative majorants. -/
theorem rdB_abs_le (M : SCClock.ClockData V) (hε : 0 ≤ M.ε) (Af At : List (Finset V) → Matrix V V ℝ)
    (hle : ∀ r x y, |Af r x y| ≤ At r x y) :
    ∀ r u w, |rdB M Af r u w| ≤ rdB M At r u w := by
  intro r
  induction r with
  | nil => intro u w; simp only [rdB]; rw [Matrix.one_apply]; split_ifs <;> simp
  | cons N r ih =>
    intro u w
    simp only [rdB]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply]
    have h1 : |∑ y, rdB M Af r u y * Af r y w| ≤ ∑ y, rdB M At r u y * At r y w := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (ih u y) (hle r y w) (abs_nonneg _) ((abs_nonneg _).trans (ih u y))
    calc |rdB M Af r u w + M.ε * ∑ y, rdB M Af r u y * Af r y w|
        ≤ |rdB M Af r u w| + M.ε * |∑ y, rdB M Af r u y * Af r y w| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hε]
      _ ≤ rdB M At r u w + M.ε * ∑ y, rdB M At r u y * At r y w :=
          add_le_add (ih u w) (mul_le_mul_of_nonneg_left h1 hε)

end c13a

/-- **Column bound through `𝖳`** (clocks.md (C12) "`(B̃_t f)² ≤ T(f²)`" applied to `B_r`): if the
majorants of `A` along the record have the action bound of `Q_{t_{i+1}}`, then
`(Σ_w B_r(v,w) f(w))² ≤ Σ_w 𝖳_{j+1}(v,w) f(w)²` for every record of length `≤ j`. -/
theorem rd_col_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (H_c12_act : C12ActStmt d)
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {α δ Cq : ℝ}
    (hCq : 0 ≤ Cq) (hδ0 : 0 < δ) (j : ℕ) (Af At : List (Finset V) → Matrix V V ℝ)
    (hAt0 : ∀ r x y, 0 ≤ At r x y) (hle : ∀ r x y, |Af r x y| ≤ At r x y)
    (hact : ∀ r : List (Finset V), r.length < j + 1 → ∀ (g : V → ℝ) (x : V),
      (∑ y, At r x y * g y) ^ 2 ≤
        ∑ y, Qu G d α Cq (((r.length : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) x y * g y ^ 2)
    (r : List (Finset V)) (hr : r.length ≤ j) (f : V → ℝ) (v : V) :
    (∑ w, rdB (rdM G T b δ j) Af r v w * f w) ^ 2 ≤
      ∑ w, Tj G d α δ Cq (j + 1) v w * f w ^ 2 := by
  set M := rdM G T b δ j
  have hε : 0 ≤ M.ε := (rd_eps_facts hδ0.le j).2.1
  set Aseq : ℕ → Matrix V V ℝ := fun i => if i < r.length then At (r.drop (r.length - i)) else 0
  have hA0 : ∀ i x y, 0 ≤ Aseq i x y := by
    intro i x y; simp only [Aseq]; split_ifs
    · exact hAt0 _ x y
    · simp
  have hQ0 : ∀ (u : ℝ) x y, 0 ≤ u → 0 ≤ Qu G d α Cq u x y := by
    intro u x y hu
    unfold Qu
    refine mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg hu _)) (sum_nonneg fun m _ => ?_)
    unfold Walks.greenLen
    exact sum_nonneg fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _
  have hAact : ∀ i, i < j + 1 → ∀ (g : V → ℝ) (x : V),
      (∑ y, Aseq i x y * g y) ^ 2 ≤
        ∑ y, Qu G d α Cq (((i : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) x y * g y ^ 2 := by
    intro i hi g x
    by_cases hir : i < r.length
    · simp only [Aseq, if_pos hir]
      have hlen : (r.drop (r.length - i)).length = i := by rw [List.length_drop]; omega
      have := hact (r.drop (r.length - i)) (by omega) g x
      rw [hlen] at this
      exact this
    · simp only [Aseq, if_neg hir, Matrix.zero_apply, zero_mul, sum_const_zero]
      rw [sq, zero_mul]
      refine sum_nonneg fun y _ => mul_nonneg (hQ0 _ x y (by positivity)) (sq_nonneg _)
  have hprod : rdB M At r = ((List.range r.length).map
      (fun i => (1 : Matrix V V ℝ) + epsJ δ (j + 1) • Aseq i)).prod := by
    rw [rdB_eq_prod]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i < r.length := List.mem_range.mp hi
    simp only [Aseq, if_pos this]
    rfl
  have hc := H_c12_act G hCq hδ0 (Nat.succ_pos j) Aseq hA0 hAact r.length (by omega)
    (fun w => |f w|) v
  rw [← hprod] at hc
  have habs := rdB_abs_le M hε Af At hle r v
  have h1 : |∑ w, rdB M Af r v w * f w| ≤ ∑ w, rdB M At r v w * |f w| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (habs w) (abs_nonneg _)
  have h0 : 0 ≤ ∑ w, rdB M At r v w * |f w| :=
    (abs_nonneg _).trans h1
  calc (∑ w, rdB M Af r v w * f w) ^ 2 = |∑ w, rdB M Af r v w * f w| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ w, rdB M At r v w * |f w|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ ∑ w, Tj G d α δ Cq (j + 1) v w * |f w| ^ 2 := hc
    _ = ∑ w, Tj G d α δ Cq (j + 1) v w * f w ^ 2 := by simp only [sq_abs]


theorem rd_sum_filter_le_len {α : Type*} (g : List α → ℝ) (N : ℕ) :
    ∀ L : List (List α), ((L.filter (fun Γ => Γ.length ≤ N)).map g).sum =
      ∑ l ∈ range (N + 1), ((L.filter (fun Γ => Γ.length = l)).map g).sum
  | [] => by simp
  | a :: L => by
    have ih := rd_sum_filter_le_len g N L
    have e : ∀ l, (((a :: L).filter (fun Γ => Γ.length = l)).map g).sum =
        (if a.length = l then g a else 0) + ((L.filter (fun Γ => Γ.length = l)).map g).sum := by
      intro l; by_cases h : a.length = l <;> simp [h]
    have e0 : (((a :: L).filter (fun Γ => Γ.length ≤ N)).map g).sum =
        (if a.length ≤ N then g a else 0) + ((L.filter (fun Γ => Γ.length ≤ N)).map g).sum := by
      by_cases h : a.length ≤ N <;> simp [h]
    calc (((a :: L).filter (fun Γ => Γ.length ≤ N)).map g).sum
        = (if a.length ≤ N then g a else 0) +
            ∑ l ∈ range (N + 1), ((L.filter (fun Γ => Γ.length = l)).map g).sum := by rw [e0, ih]
      _ = ∑ l ∈ range (N + 1), ((if a.length = l then g a else 0) +
            ((L.filter (fun Γ => Γ.length = l)).map g).sum) := by
          rw [sum_add_distrib]
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range]
          congr 1
          by_cases h : a.length ≤ N
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
      _ = _ := sum_congr rfl (fun l _ => (e l).symm)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The descent configuration of the record `r` at the grid `j`: available set, the model
activities, discount `t_k = gridT ε k`, slot order. -/
def rdKappa (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ) (j : ℕ)
    (ord : Finset V → V → List V) (r : List (Finset V)) : DescCfg V :=
  ⟨(rdM G T b δ j).avail (SCClock.annSet r), b, SCClock.gridT (rdM G T b δ j).ε r.length, ord⟩

/-- **The majorant `Ã_r` of `A_r`** (clocks.md (C12) "`B̃_t` … with the entries in (C10) replaced by
the above positive path sums and a fixed sufficiently large factor per piece"):
`C_A Σ_{l ≤ cutL} intRow(κ_r, x, l, z)` at available sources before the horizon, else `0`. -/
def rdAt (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d j : ℕ)
    (r : List (Finset V)) : Matrix V V ℝ := fun x z =>
  if r.length < j + 1 ∧ x ∈ (rdM G T b δ j).avail (SCClock.annSet r) then
    rdCA d * ∑ l ∈ range (cutL α δ (j + 1) r.length + 1),
      intRow G d (rdKappa G T b δ j (rdOrd G) r) x l z
  else 0

theorem rd_intRow_nonneg {d : ℕ} (hb : ∀ v, 0 ≤ b v) (κ : DescCfg V) (hκ : κ.b = b) (x : V)
    (l : ℕ) (z : V) : 0 ≤ intRow G d κ x l z := by
  unfold intRow
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨Γ, -, rfl⟩ := hy
  refine rd_intW_nonneg d (fun v => ?_) Γ
  unfold bDisc; rw [hκ]; exact mul_nonneg (hb v) (Real.exp_pos _).le

theorem rdAt_nonneg {α : ℝ} {d j : ℕ} (hb : ∀ v, 0 ≤ b v) (r : List (Finset V)) (x z : V) :
    0 ≤ rdAt G T b α δ d j r x z := by
  unfold rdAt
  split_ifs
  · exact mul_nonneg (by linarith [one_le_rdCA d])
      (sum_nonneg fun l _ => rd_intRow_nonneg hb _ rfl x l z)
  · exact le_rfl

theorem rd_abs_A_le_At {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (x z : V) :
    |rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) (rdOrd G) α δ j) r x z| ≤
      rdAt G T b α δ d j r x z := by
  unfold rdAt
  by_cases hc : r.length < j + 1 ∧ x ∈ (rdM G T b δ j).avail (SCClock.annSet r)
  · rw [if_pos hc]
    refine (rd_A_le hd hdeg hb hδ (rdOrd_isSlotOrder G) α j r x z).trans (le_of_eq ?_)
    congr 1
    rw [rd_sum_filter_le_len]
    rfl
  · rw [if_neg hc]
    have h0 : rdRs (rdM G T b δ j) (rdOrd G) α δ j r x = 0 := by
      funext w; unfold rdRs; rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩)]; rfl
    unfold rdAf
    rw [Matrix.mul_apply]
    simp [h0]

/-- **The action bound of the majorant** (clocks.md (C12) "take `Q_t = C t^{-α} Σ_{m ≤ t^{-α}} G_m`
by Cauchy–Schwarz over lengths"), with `C_q = 2 C_A² C_I`. -/
theorem rdAt_action {d : ℕ} {cI CI : ℝ} (hcI : 0 < cI)
    (hCI : 0 ≤ CI)
    (hI : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
            CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {α : ℝ} (hα : 0 < α) (j : ℕ) (r : List (Finset V)) (hr : r.length < j + 1)
    (g : V → ℝ) (x : V) :
    (∑ y, rdAt G T b α δ d j r x y * g y) ^ 2 ≤
      ∑ y, Qu G d α (2 * rdCA d ^ 2 * CI) (((r.length : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) x y *
        g y ^ 2 := by
  set u : ℝ := ((r.length : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ) with hu
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hj]
    have : ((r.length : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast hr
    nlinarith
  set N := cutL α δ (j + 1) r.length
  have hN : N = ⌊u ^ (-α)⌋₊ := rfl
  have hupow : 1 ≤ u ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
  have hN1 : ((N : ℝ) + 1) ≤ 2 * u ^ (-α) := by
    have := Nat.floor_le (le_trans zero_le_one hupow)
    rw [← hN] at this; linarith
  have hG0 : ∀ l y, 0 ≤ Walks.greenLen G d l x y := fun l y => by
    unfold Walks.greenLen
    exact sum_nonneg fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _
  have hS0 : ∀ l, 0 ≤ ∑ z, Walks.greenLen G d l x z * g z ^ 2 := fun l =>
    sum_nonneg fun z _ => mul_nonneg (hG0 l z) (sq_nonneg _)
  have hRHS : ∑ y, Qu G d α (2 * rdCA d ^ 2 * CI) u x y * g y ^ 2 =
      2 * rdCA d ^ 2 * CI * u ^ (-α) * ∑ l ∈ range (N + 1),
        ∑ z, Walks.greenLen G d l x z * g z ^ 2 := by
    unfold Qu
    rw [← hN]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
    ring
  rw [hRHS]
  have hRHS0 : 0 ≤ 2 * rdCA d ^ 2 * CI * u ^ (-α) * ∑ l ∈ range (N + 1),
      ∑ z, Walks.greenLen G d l x z * g z ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun l _ => hS0 l)
  unfold rdAt
  by_cases hc : r.length < j + 1 ∧ x ∈ (rdM G T b δ j).avail (SCClock.annSet r)
  swap
  · simp only [if_neg hc, zero_mul, sum_const_zero]; rw [sq, zero_mul]; exact hRHS0
  simp only [if_pos hc]
  set κ := rdKappa G T b δ j (rdOrd G) r
  have hval : κ.Valid G d x := by
    refine ⟨hc.2, hb, ?_, rdOrd_isSlotOrder G⟩
    have hε1 := (rd_eps_facts hδ0.le j).2.2.2
    have hε0 := (rd_eps_facts hδ0.le j).2.1
    have := (SCClock.gridT_bounds hε1 r.length).1
    change 0 ≤ SCClock.gridT (rdM G T b δ j).ε r.length
    have h2 : (0 : ℝ) ≤ (r.length : ℝ) * epsJ δ (j + 1) := mul_nonneg (Nat.cast_nonneg _) hε0
    exact le_trans h2 this
  set c := rdCA d
  have hswap : ∑ y, (c * ∑ l ∈ range (N + 1), intRow G d κ x l y) * g y =
      c * ∑ l ∈ range (N + 1), ∑ y, intRow G d κ x l y * g y := by
    calc ∑ y, (c * ∑ l ∈ range (N + 1), intRow G d κ x l y) * g y
        = ∑ y, ∑ l ∈ range (N + 1), c * (intRow G d κ x l y * g y) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun l _ => by ring
      _ = ∑ l ∈ range (N + 1), ∑ y, c * (intRow G d κ x l y * g y) := sum_comm
      _ = c * ∑ l ∈ range (N + 1), ∑ y, intRow G d κ x l y * g y := by
          rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [mul_sum]
  rw [hswap]
  set a : ℕ → ℝ := fun l => ∑ y, intRow G d κ x l y * g y
  have hal : ∀ l, a l ^ 2 ≤ CI * ∑ z, Walks.greenLen G d l x z * g z ^ 2 := by
    intro l
    refine (hI V G hdeg κ x hval l g).trans ?_
    have hexp : Real.exp (-(cI * min κ.τ 1 * l)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      have : 0 ≤ min κ.τ 1 := le_min hval.2.2.1 zero_le_one
      positivity
    exact mul_le_mul_of_nonneg_right (by nlinarith) (hS0 l)
  have hc0 : 0 ≤ c := by linarith [one_le_rdCA d]
  calc (c * ∑ l ∈ range (N + 1), a l) ^ 2 = c ^ 2 * (∑ l ∈ range (N + 1), a l) ^ 2 := by ring
    _ ≤ c ^ 2 * (((range (N + 1)).card : ℝ) * ∑ l ∈ range (N + 1), a l ^ 2) :=
        mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg c)
    _ ≤ c ^ 2 * (((N : ℝ) + 1) * ∑ l ∈ range (N + 1),
          CI * ∑ z, Walks.greenLen G d l x z * g z ^ 2) := by
        rw [card_range]; push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => hal l)
          (by positivity)) (sq_nonneg c)
    _ = (c ^ 2 * CI) * ((N : ℝ) + 1) * ∑ l ∈ range (N + 1),
          ∑ z, Walks.greenLen G d l x z * g z ^ 2 := by rw [← mul_sum]; ring
    _ ≤ (c ^ 2 * CI) * (2 * u ^ (-α)) * ∑ l ∈ range (N + 1),
          ∑ z, Walks.greenLen G d l x z * g z ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun l _ => hS0 l)
        exact mul_le_mul_of_nonneg_left hN1 (by positivity)
    _ = _ := by ring



/-- **The rows of `R^{l,+}`** (clocks.md (C13) "(C11) to the rows"): by (C10) and Minkowski over
the dyadic blocks, `‖R^{l,+}_r(w,·)‖² ≤ C_R² (Σ_{i large} √blockInt(κ_r, w, i))²`. -/
theorem rd_Rlp_row_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α A M' : ℝ) (j : ℕ) (r : List (Finset V))
    (w : V) :
    ∑ z, rdRlp G T b α δ d A M' j r w z ^ 2 ≤
      rdCR d ^ 2 * (∑ i ∈ (range (Fintype.card V + 2)).filter (fun i => IsLargeRow G d A M' i w),
        Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i)) ^ 2 := by
  set M := rdM G T b δ j
  set S := M.avail (SCClock.annSet r)
  set k := r.length
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hW0 : ∀ Γ, 0 ≤ W Γ := fun Γ => rd_intW_nonneg d hbd Γ
  set s' := (range (Fintype.card V + 2)).filter (fun i => IsLargeRow G d A M' i w)
  set Pb : ℕ → V → ℝ := fun i z => (((SCGen.opaths (rdOrd G) S w z).filter
    (fun Γ => 2 ^ i ≤ Γ.length ∧ Γ.length < 2 ^ (i + 1))).map W).sum
  have hPb0 : ∀ i z, 0 ≤ Pb i z := fun i z =>
    List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact hW0 Γ
  have hpt : ∀ z, |rdRlp G T b α δ d A M' j r w z| ≤ rdCR d * ∑ i ∈ s', Pb i z := by
    intro z
    have hR : |rdRlp G T b α δ d A M' j r w z| ≤ rdCR d *
        (((SCGen.opaths (rdOrd G) S w z).filter (fun Γ => cutL α δ (j + 1) k < Γ.length ∧
          IsLargeRow G d A M' (Nat.log 2 Γ.length) w)).map W).sum := by
      unfold rdRlp
      split_ifs with hc
      · exact rd_R_paths_le hd hdeg hb hδ (rdOrd_isSlotOrder G) j r w z _ (by simp)
      · rw [abs_zero]
        exact mul_nonneg (rdCR_nonneg d) (List.sum_nonneg fun y hy => by
          rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact hW0 Γ)
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (rdCR_nonneg d))
    refine rd_filter_sum_le_family W hW0 _ s' (fun i Γ => 2 ^ i ≤ Γ.length ∧ Γ.length < 2 ^ (i + 1))
      _ (fun Γ hΓ hP => ?_)
    refine ⟨Nat.log 2 Γ.length, ?_, ?_, ?_⟩
    · rw [mem_filter, mem_range]
      refine ⟨?_, hP.2⟩
      have hlen := rd_opathsN_len (rdOrd G) z _ S w Γ hΓ
      have hS : S.card ≤ Fintype.card V := card_le_univ S
      have := Nat.log_le_self 2 Γ.length
      omega
    · exact Nat.pow_log_le_self 2 (by omega)
    · exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hsq : ∀ z, rdRlp G T b α δ d A M' j r w z ^ 2 ≤ (rdCR d * ∑ i ∈ s', Pb i z) ^ 2 := by
    intro z
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpt z) 2
  calc ∑ z, rdRlp G T b α δ d A M' j r w z ^ 2 ≤ ∑ z, (rdCR d * ∑ i ∈ s', Pb i z) ^ 2 :=
        sum_le_sum fun z _ => hsq z
    _ = rdCR d ^ 2 * ∑ z, (∑ i ∈ s', Pb i z) ^ 2 := by rw [mul_sum]; congr 1; ext z; ring
    _ ≤ rdCR d ^ 2 * (∑ i ∈ s', Real.sqrt (∑ z, Pb i z ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (rd_minkowski s' Pb) (sq_nonneg _)
    _ = _ := rfl

/-! ## The assembly of `RdC13Stmt` -/

theorem rd_eps_pos {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : 0 < epsJ δ (j + 1) := by
  unfold epsJ
  have h : Real.exp (-(δ / ((j + 1 : ℕ) : ℝ))) < 1 := by
    have : 0 < δ / ((j + 1 : ℕ) : ℝ) := by positivity
    calc Real.exp (-(δ / ((j + 1 : ℕ) : ℝ))) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith

theorem rd_gridT_le {δ : ℝ} (hδ : 0 ≤ δ) (j k : ℕ) (hk : k ≤ j + 1) :
    SCClock.gridT (epsJ δ (j + 1)) k ≤ δ := by
  have hf := rd_eps_facts hδ j
  have hlog : Real.log (1 - epsJ δ (j + 1)) ≤ 0 :=
    Real.log_nonpos (by linarith [hf.2.2.2]) (by linarith [hf.2.1])
  have e := hf.1
  unfold SCClock.gridT at e ⊢
  have hk' : (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  nlinarith

theorem rd_gridT_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (j k : ℕ) : 0 ≤ SCClock.gridT (epsJ δ (j + 1)) k := by
  have hf := rd_eps_facts hδ j
  have := (SCClock.gridT_bounds hf.2.2.2 k).1
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) hf.2.1) this

theorem rd_Vs_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) {A M' : ℝ} (hM' : 0 < M') (s : ℕ) (x : V) :
    0 ≤ Vs G d A M' s x := by
  unfold Vs
  split_ifs with h
  · exact le_trans (mul_nonneg hM'.le (Real.rpow_nonneg (Nat.cast_nonneg s) _)) h
  · exact le_rfl

theorem rd_V'r_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) {A M' : ℝ} (hM' : 0 < M') (k : ℕ) (x : V) :
    0 ≤ V'r G d A M' k x := by
  unfold V'r
  split_ifs
  · exact sum_nonneg fun u _ => add_nonneg (rd_Vs_nonneg G d hM' _ u) (rd_Vs_nonneg G d hM' _ u)
  · exact le_rfl

theorem rd_sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) by rw [← Real.exp_add]; ring_nf]
  exact Real.sqrt_mul_self (Real.exp_pos _).le

/-- **`RdC13Stmt`, proved from its inputs** (clocks.md (C13); `c11` (unpacked at one `J`),
`c12_act`, `intW_sq_le` (unpacked), `c12_GT` (unpacked, for `𝖳 ≥ 0` and `𝖳 ≤ C G`)), with
`C_q = 2 C_A² C_I` and constant `C₁₃ = C_R² C₁₁ · 16/c`. -/
theorem rd_c13 {d : ℕ} (hd : 2 ≤ d) (H_c12_act : C12ActStmt d) {cI CI : ℝ} (hcI : 0 < cI)
    (hCI : 0 ≤ CI)
    (hI : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
            CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c A M' C11 CJ J : ℝ} (hc : 0 < c) (hM' : 0 < M') (hC11 : 0 ≤ C11)
    (hblock : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
        blockInt G d κ x k ≤
          if IsLargeRow G d A M' k x then
            C11 * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M' k x
          else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)))
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {CT : ℝ}
    (hTj : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ j : ℕ, 0 < j →
        (∀ x z, 0 ≤ Tj G d α δ (2 * rdCA d ^ 2 * CI) j x z) ∧
        ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α δ (2 * rdCA d ^ 2 * CI) j y z ≤
          CT * Walks.greenFn G d x z) :
    RdC13Stmt d α δ (2 * rdCA d ^ 2 * CI) A M' (rdCR d ^ 2 * C11 * (16 / c)) := by
  intro V _ _ G _ hdeg T b hb hbT v hv
  have hd0 : 0 < d := by omega
  set Cq := 2 * rdCA d ^ 2 * CI with hCq_def
  have hCq : 0 ≤ Cq := by positivity
  set s' : V → Finset ℕ := fun w => (range (Fintype.card V + 2)).filter
    (fun i => IsLargeRow G d A M' i w)
  have hs' : ∀ w, s' w ⊆ range (Fintype.card V + 2) := fun w => filter_subset _ _
  set Dw : V → ℝ := fun w => (∑ i ∈ s' w, Real.sqrt (2 ^ i * V'r G d A M' i w)) ^ 2
  have hDw0 : ∀ w, 0 ≤ Dw w := fun w => sq_nonneg _
  refine ⟨rdCR d ^ 2 * C11 * CT * ∑ w, Walks.greenFn G d v w * Dw w, 0, fun j _ => ?_⟩
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun x => (hb x).1) hδ0.le j
  have hε0 : 0 < M.ε := rd_eps_pos hδ0 j
  have hε1 : M.ε < 1 := (rd_eps_facts hδ0.le j).2.2.2
  obtain ⟨hT0, hTG⟩ := hTj V G hdeg (j + 1) (Nat.succ_pos j)
  set Bk : ℕ → V → ℝ := fun k w => rdCR d ^ 2 * C11 *
    (∑ i ∈ s' w, Real.exp (-(c * SCClock.gridT M.ε k * 2 ^ i / 2)) *
      Real.sqrt (2 ^ i * V'r G d A M' i w)) ^ 2
  have hBk0 : ∀ k w, 0 ≤ Bk k w := fun k w => by positivity
  -- the rows of `R^{l,+}`
  have hrow : ∀ r : List (Finset V), r.length < j + 1 → ∀ w,
      ∑ z, rdRlp G T b α δ d A M' j r w z ^ 2 ≤ Bk r.length w := by
    intro r hr w
    by_cases hw : w ∈ M.avail (SCClock.annSet r)
    · refine (rd_Rlp_row_le hd0 hdeg hb hδ0.le α A M' j r w).trans ?_
      have hτ0 := rd_gridT_nonneg hδ0.le j r.length
      have hτ1 : SCClock.gridT M.ε r.length ≤ 1 := (rd_gridT_le hδ0.le j r.length hr.le).trans hδ1
      have hval : (rdKappa G T b δ j (rdOrd G) r).Valid G d w :=
        ⟨hw, hb, hτ0, rdOrd_isSlotOrder G⟩
      have hblk : ∀ i ∈ s' w, Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i) ≤
          Real.sqrt C11 * (Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i / 2)) *
            Real.sqrt (2 ^ i * V'r G d A M' i w)) := by
        intro i hi
        have hL : IsLargeRow G d A M' i w := (mem_filter.mp hi).2
        have h1 := hblock V G hdeg _ w hval i
        rw [if_pos hL] at h1
        have hmin : min (rdKappa G T b δ j (rdOrd G) r).τ 1 = SCClock.gridT M.ε r.length :=
          min_eq_left hτ1
        rw [hmin] at h1
        refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
        rw [show C11 * Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i)) * 2 ^ i *
            V'r G d A M' i w = C11 * (Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i)) *
              (2 ^ i * V'r G d A M' i w)) by ring,
          Real.sqrt_mul hC11, Real.sqrt_mul (Real.exp_pos _).le, rd_sqrt_exp]
        congr 2; ring
      have hsum : ∑ i ∈ s' w, Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i) ≤
          Real.sqrt C11 * ∑ i ∈ s' w, Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i / 2)) *
            Real.sqrt (2 ^ i * V'r G d A M' i w) := by
        rw [mul_sum]; exact sum_le_sum hblk
      have hs0 : 0 ≤ ∑ i ∈ s' w, Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i) :=
        sum_nonneg fun i _ => Real.sqrt_nonneg _
      have hsq := pow_le_pow_left₀ hs0 hsum 2
      rw [mul_pow, Real.sq_sqrt hC11] at hsq
      calc rdCR d ^ 2 * (∑ i ∈ s' w,
            Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i)) ^ 2
          ≤ rdCR d ^ 2 * (C11 * (∑ i ∈ s' w,
              Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i / 2)) *
                Real.sqrt (2 ^ i * V'r G d A M' i w)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = Bk r.length w := by simp only [Bk]; ring
    · have h0 : ∀ z, rdRlp G T b α δ d A M' j r w z = 0 := by
        intro z; unfold rdRlp; rw [if_neg (fun h => hw h.2.1)]
      simp only [h0]; norm_num; exact hBk0 _ _
  -- the columns through `𝖳`
  have hcol : ∀ r : List (Finset V), r.length < j + 1 →
      ∑ z, ((rdBm G T b α δ j r * rdRlp G T b α δ d A M' j r) v z) ^ 2 ≤
        ∑ w, Tj G d α δ Cq (j + 1) v w * ∑ z, rdRlp G T b α δ d A M' j r w z ^ 2 := by
    intro r hr
    have hz : ∀ z, ((rdBm G T b α δ j r * rdRlp G T b α δ d A M' j r) v z) ^ 2 ≤
        ∑ w, Tj G d α δ Cq (j + 1) v w * rdRlp G T b α δ d A M' j r w z ^ 2 := by
      intro z
      rw [Matrix.mul_apply]
      exact rd_col_le H_c12_act G hCq hδ0 j _ (rdAt G T b α δ d j)
        (fun r x y => rdAt_nonneg (fun x => (hb x).1) r x y)
        (fun r x y => rd_abs_A_le_At hd0 hdeg hb hδ0.le α j r x y)
        (fun r hr g x => rdAt_action hcI hCI hI hdeg hb hδ0 hδ1 hα j r hr g x)
        r (by omega) (fun w => rdRlp G T b α δ d A M' j r w z) v
    calc _ ≤ ∑ z, ∑ w, Tj G d α δ Cq (j + 1) v w * rdRlp G T b α δ d A M' j r w z ^ 2 :=
          sum_le_sum fun z _ => hz z
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun w _ => by rw [mul_sum]
  -- summing over records, steps and sources
  have hV'0 : ∀ i w, 0 ≤ V'r G d A M' i w := fun i w => rd_V'r_nonneg G d hM' i w
  have hstep : ∀ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      ∑ z, ((rdBm G T b α δ j r * rdRlp G T b α δ d A M' j r) v z) ^ 2 ≤
      M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := by
    intro k hk
    have hk' : k < j + 1 := mem_range.mp hk
    calc ∑ r ∈ M.recs k, M.recordProb r * M.ε *
          ∑ z, ((rdBm G T b α δ j r * rdRlp G T b α δ d A M' j r) v z) ^ 2
        ≤ ∑ r ∈ M.recs k, M.recordProb r * M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := by
          refine sum_le_sum fun r hr => ?_
          have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
            (SCClock.ClockData.recordProb_nonneg hM r) hε0.le)
          refine (hcol r (by omega)).trans (sum_le_sum fun w _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (hT0 v w)
          rw [← hlen]; exact hrow r (by omega) w
      _ = M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := by
          rw [← sum_mul, ← sum_mul, SCClock.ClockData.sum_recordProb hM k, one_mul]
  have htime : ∀ w, ∑ k ∈ range (j + 1), M.ε * Bk k w ≤
      rdCR d ^ 2 * C11 * (M.ε * Dw w + 16 / c * V'fun G d A M' w) := by
    intro w
    have h1 := rd_time_kernel hc hε0 hε1 (j + 1) (Fintype.card V + 2) (s' w) (hs' w)
      (fun i => V'r G d A M' i w) (fun i => hV'0 i w)
    have h2 : ∑ i ∈ s' w, V'r G d A M' i w ≤ V'fun G d A M' w :=
      sum_le_sum_of_subset_of_nonneg (hs' w) (fun i _ _ => hV'0 i w)
    have hK0 : 0 ≤ rdCR d ^ 2 * C11 := by positivity
    calc ∑ k ∈ range (j + 1), M.ε * Bk k w
        = rdCR d ^ 2 * C11 * ∑ k ∈ range (j + 1), M.ε *
            (∑ i ∈ s' w, Real.exp (-(c * SCClock.gridT M.ε k * 2 ^ i / 2)) *
              Real.sqrt (2 ^ i * V'r G d A M' i w)) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by simp only [Bk]; ring
      _ ≤ rdCR d ^ 2 * C11 * (M.ε * Dw w + 16 / c * ∑ i ∈ s' w, V'r G d A M' i w) :=
          mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ rdCR d ^ 2 * C11 * (M.ε * Dw w + 16 / c * V'fun G d A M' w) := by
          apply mul_le_mul_of_nonneg_left _ hK0
          have : 0 ≤ 16 / c := by positivity
          nlinarith
  have hTle : ∀ w, Tj G d α δ Cq (j + 1) v w ≤ CT * Walks.greenFn G d v w := by
    intro w
    refine le_trans ?_ (hTG v w)
    rw [← Finset.add_sum_erase _ _ (mem_univ v), Walks.greenFn_self, one_mul]
    exact le_add_of_nonneg_right (sum_nonneg fun y _ =>
      mul_nonneg (Walks.greenFn_nonneg G d v y) (hT0 y w))
  have hεj : M.ε ≤ 1 / ((j : ℝ) + 1) := by
    have h := (rd_eps_facts hδ0.le j).2.2.1
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    exact h.trans (div_le_div_of_nonneg_right hδ1 hj.le)
  have hK0 : 0 ≤ rdCR d ^ 2 * C11 := by positivity
  calc ∑ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        ∑ z, ((rdBm G T b α δ j r * rdRlp G T b α δ d A M' j r) v z) ^ 2
      ≤ ∑ k ∈ range (j + 1), M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := sum_le_sum hstep
    _ = ∑ w, Tj G d α δ Cq (j + 1) v w * ∑ k ∈ range (j + 1), M.ε * Bk k w := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun w _ => sum_congr rfl fun k _ => by ring
    _ ≤ ∑ w, Tj G d α δ Cq (j + 1) v w *
          (rdCR d ^ 2 * C11 * (M.ε * Dw w + 16 / c * V'fun G d A M' w)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (htime w) (hT0 v w)
    _ = rdCR d ^ 2 * C11 * (16 / c) * TV' G d α δ Cq A M' (j + 1) v +
          M.ε * (rdCR d ^ 2 * C11 * ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w) := by
        unfold TV'
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun w _ => by ring
    _ ≤ rdCR d ^ 2 * C11 * (16 / c) * TV' G d α δ Cq A M' (j + 1) v +
          rdCR d ^ 2 * C11 * CT * (∑ w, Walks.greenFn G d v w * Dw w) / ((j : ℝ) + 1) := by
        refine add_le_add le_rfl ?_
        have h1 : ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w ≤
            CT * ∑ w, Walks.greenFn G d v w * Dw w := by
          rw [mul_sum]
          exact sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_right (hTle w) (hDw0 w); linarith
        have h2 : 0 ≤ ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w :=
          sum_nonneg fun w _ => mul_nonneg (hT0 v w) (hDw0 w)
        calc M.ε * (rdCR d ^ 2 * C11 * ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w)
            ≤ 1 / ((j : ℝ) + 1) * (rdCR d ^ 2 * C11 * (CT * ∑ w, Walks.greenFn G d v w * Dw w)) :=
              mul_le_mul hεj (mul_le_mul_of_nonneg_left h1 hK0) (mul_nonneg hK0 h2)
                (by positivity)
          _ = _ := by ring

end c13

/-! ## §M. A (C14) input: the discrete `∫ E RRᵀ = Y_0 − E Y_δ` -/

section c14in

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rdB_zero (M : SCClock.ClockData V) :
    ∀ r : List (Finset V), rdB M (rdAf M (fun _ => 0)) r = 1
  | [] => rfl
  | _ :: r => by
    simp only [rdB, rdB_zero M r, rdAf, Matrix.zero_mul, smul_zero, add_zero, Matrix.mul_one]

/-- **The (C14) input `Σ_k εE[RRᵀ] = Y_0 − E[Y_K] + O_n(ε)`** (clocks.md §5 "the off-diagonal part
of `∫_0^δ E R_tR_tᵀ dt = Y_0 − E Y_δ`"), from `row_disc_c9` at `R^s = 0` (then `A = 0`, `B = I`). -/
theorem rd_c9_zero {M : SCClock.ClockData V} (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1)
    {amin : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v) {K : ℕ} (hKε : (K : ℝ) * M.ε ≤ 1)
    (x y : V) :
    |∑ r ∈ M.recs K, M.recordProb r * SCClock.C9.Ymat M (SCClock.annSet r) K x y -
        SCClock.C9.Ymat M ∅ 0 x y +
        ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * (M.ε * (rdR M r * (rdR M r)ᵀ) x y)| ≤
      rdCn (Fintype.card V : ℝ) amin 0 * M.ε := by
  have h := row_disc_c9 hM hεn hamin ha (fun _ => 0) hKε (fun _ _ => rfl) le_rfl
    (fun r u w => by simp [rdAf]) x y
  simp only [rdB_zero, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, Matrix.zero_mul,
    Matrix.transpose_zero, sub_zero, zero_sub, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    Matrix.neg_mul, mul_neg, sum_neg_distrib] at h
  convert h using 2
  ring

end c14in

/-! ## §J. The reduction of the node to (C14) and the rest (`hrest`; split further in §N) -/

/-- **The reduction of ROW-DISC to (C14) and the rest** (sorry-free): with `RdC13Stmt` proved
(`rd_c13`), `RowDiscStmt d` follows from `c11`, `c12_GT`, `c12_act`, `intW_sq_le` and the statement
that for the decay rate `c` of `c11` there is a `J` such that, for every output `A, M', C₁₁, C_J`
of `c11` at `J`, some admissible `α, δ` carry `RdC14Stmt` and `RdRestStmt`. -/
theorem row_disc_of_c14_rest {d : ℕ} (hd : 2 ≤ d) (H_intW_sq_le : IntWSqStmt d)
    (H_c11 : C11Stmt d) (H_c12_GT : C12GTStmt d) (H_c12_act : C12ActStmt d)
    (hrest : ∀ c : ℝ, 0 < c → ∃ J : ℝ, 0 < J ∧ ∀ A M' C11 CJ : ℝ, 0 < A → 0 < M' → 0 ≤ C11 →
      0 ≤ CJ →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M' x) ∧ PotLe G d (V'fun G d A M') CJ) →
      ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M') →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
          blockInt G d κ x k ≤
            if IsLargeRow G d A M' k x then
              C11 * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M' k x
            else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J))) →
      ∃ α δ C14 CR : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C14 ∧ 0 ≤ CR ∧
        RdC14Stmt d α δ C14 ∧ RdRestStmt d α δ A M' CR) :
    RowDiscStmt d := by
  obtain ⟨cI, CI, hcI, hCI, hI⟩ := H_intW_sq_le
  obtain ⟨c, hc, h11⟩ := H_c11
  obtain ⟨J, hJ, hrestJ⟩ := hrest c hc
  obtain ⟨A, M', C11, CJ, hA, hM', hC11, hCJ, hV', hVcyc, hblock⟩ := h11 J hJ
  obtain ⟨α, δ, C14, CR, hα0, hα1, hδ0, hδ1, hC14, hCR, H14, HR⟩ :=
    hrestJ A M' C11 CJ hA hM' hC11 hCJ hV' hVcyc hblock
  have hCq : 0 ≤ 2 * rdCA d ^ 2 * CI := by positivity
  obtain ⟨CT, -, hTj⟩ := H_c12_GT hα0 hα1 hδ0 hδ1 hCq
  have H13 := rd_c13 hd H_c12_act hcI hCI hI hc hM' hC11 hblock hα0 hδ0 hδ1 hTj
  exact row_disc_of_split hd H_c12_GT ⟨α, δ, 2 * rdCA d ^ 2 * CI, A, M',
    rdCR d ^ 2 * C11 * (16 / c), C14, CR, hα0, hα1, hδ0, hδ1, hCq, hA, hM',
    by positivity, hC14, hCR, ⟨CJ, hV'⟩, hVcyc, H13, H14, HR⟩

/-! ## §N. Plan v2 (round-2 planner, 2026-12-23): the split of `hrest` into five frozen sub-nodes,
two helpers, and the sorry-free composition

`hrest` of `row_disc_of_c14_rest` asks, for `c11`'s rate `c`, for a `J` and then, for every output
`A, M', C₁₁, C_J` of `c11` at `J`, for admissible `α, δ` carrying `RdC14Stmt` and `RdRestStmt`.
Plan v2 splits:
* `RdC14Stmt` = (C14) for `R^o` (`RdC14oStmt`) + (C14) for `B_rR^l_r − R^o_r` (`RdC14dStmt`)
  (clocks.md §5: "Thus (C14) holds with `R_t^o`. … The difference `B_tR_t^l − R_t^o` therefore has
  operator norm at most `Ct^{-α}`, which is square integrable"), via `(a+b)² ≤ 2a² + 2b²`;
* `RdRestStmt` = terminal (`RdTermStmt`) − short–short (`RdSSStmt`) + small-source long–long
  (`RdLLsStmt`), since `rdRest = rdTerm − rdSS + (rdLL − rdLLp)`, via
  `(a − b + c)² ≤ 3(a² + b² + c²)`. Each part is a sub-sum of the positive expansion of clocks.md §5
  ("For the rest expand both prefix series … Group terms by the least dyadic `r ≥ max(1+k+L, b)`"),
  so (C15) holds for each part with the same proof, and `dyadic_cs` closes each part separately.

Order of constants (clocks.md §5 and report §5.2): the (C15) exponent `J₁₅` with
`J₁₅(2 − p') > D₀ + 10` → `α` small → the (C11) cutoff exponent `J` **last** ("In the other case
the small source row in (C11) gains an arbitrarily large inverse power of `b^{α/2}`. Choose that
cutoff exponent last") → `A, M'` (outputs of `c11` at `J`) → `δ`. The node propositions follow this
order: `∃ α₀, ∀ α ≤ α₀, (∃ J, ∀ c11-outputs at J,) ∃ δ₀, ∀ δ ≤ δ₀, ∃ C, Stmt`. -/

section plan2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`R^o_r`**: `R_r` of the model experiment with its diagonal removed (clocks.md §5 "Remove the
diagonal of `R_t`, obtaining `R_t^o`"). -/
def rdRo (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ) (j : ℕ)
    (r : List (Finset V)) : Matrix V V ℝ := fun x z =>
  if x = z then 0 else rdR (rdM G T b δ j) r x z

/-- The fixed-length interior-weight kernel of a configuration, restricted to sources in its
vertex set: `IW_l(x,z) = [x ∈ κ.T] intRow(κ,x,l,z)` (clocks.md (C10) "`W` is `d^{-m}` times the
product of `d p_j` over interior cavity sites only"). -/
def rdIntRowT (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (κ : DescCfg V) (l : ℕ) :
    Matrix V V ℝ := fun x z =>
  if x ∈ κ.T then intRow G d κ x l z else 0

/-- **A chain of pieces**: the ordered product `IW_{l₁}^{κ₁} ⋯ IW_{l_n}^{κ_n}` (clocks.md §5 "Write
`k, L` for the total number and total length of their pieces"; the matched paths of (C15) are two
such chains with a common endpoint). The empty chain is the identity. -/
def rdChainK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (L : List (DescCfg V × ℕ)) :
    Matrix V V ℝ :=
  (L.map (fun q => rdIntRowT G d q.1 q.2)).prod

/-- An admissible piece inside the vertex set `T`: configuration set `⊆ T`, activities in
`[0, λ_c]`, discount `τ ≥ 0`, a slot order. -/
def RdPieceOK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (T : Finset V)
    (q : DescCfg V × ℕ) : Prop :=
  q.1.T ⊆ T ∧ (∀ v, 0 ≤ q.1.b v ∧ q.1.b v ≤ lamc d) ∧ 0 ≤ q.1.τ ∧ SCGen.IsSlotOrder G q.1.ord

end plan2

/-! ### The frozen sub-statements (plan v2) -/

/-- **[C14-O] (C14) for `R^o`** (clocks.md §5: "Remove the diagonal of `R_t`, obtaining `R_t^o`.
On `𝓑` the off-diagonal part of `∫_0^δ E R_tR_tᵀ dt = Y_0 − E Y_δ` has bounded operator norm by §2.
The two cross terms involving the diagonal of `R_t` and `R_t^o` have the same bound, since their
off-diagonal entries are the normalized covariances times bounded diagonal factors. Each diagonal
entry of `R_t^o(R_t^o)ᵀ` is bounded by the all-length Euclidean row bound of §2 after omitting
endpoint steps as in (C10). Thus (C14) holds with `R_t^o`"), discrete, `𝓑 = 𝓑_1`, for all grids
beyond an instance threshold. -/
def RdC14oStmt (d : ℕ) (δ C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
      (∀ x ∈ T, 0 < b x) →
        ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ f : V → ℝ,
          (∀ x, x ∉ ballX P (SCGreen.barePath P u) 1 → f x = 0) →
          ∑ k ∈ range (j + 1), ∑ r ∈ (rdM P.GS T b δ j).recs k,
            (rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
              ∑ z, (∑ x, rdRo P.GS T b δ j r x z * f x) ^ 2 ≤
            C * ∑ x, f x ^ 2

/-- **[C14-D] (C14) for the difference `B_rR^l_r − R^o_r`** (clocks.md §5: "Now
`‖R_t^o − R_t^l‖ ≤ Ct^{-α}`, `‖R_t^l‖ ≤ C/t`, `‖B_t − I‖ ≤ Ct^{1−α}`. The first two estimates sum
the single-length bounds and the last follows from the ordered integral. The difference
`B_tR_t^l − R_t^o` therefore has operator norm at most `Ct^{-α}`, which is square integrable"),
discrete, in the form needed for (C14): the time-summed squared norm of `(B_rR^l_r − R^o_r)ᵀf`. -/
def RdC14dStmt (d : ℕ) (α δ C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
      (∀ x ∈ T, 0 < b x) →
        ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ f : V → ℝ,
          (∀ x, x ∉ ballX P (SCGreen.barePath P u) 1 → f x = 0) →
          ∑ k ∈ range (j + 1), ∑ r ∈ (rdM P.GS T b δ j).recs k,
            (rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
              ∑ z, (∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r -
                rdRo P.GS T b δ j r) x z * f x) ^ 2 ≤
            C * ∑ x, f x ^ 2

/-- **[REST-TERM] The rest bound for the terminal term** `E[B_{j+1}Y_{j+1}B_{j+1}ᵀ](v,x)`
(`rdTerm`; clocks.md §5 "For the rest expand both prefix series. … In the terminal term the sole
`Y_δ` supplies one main piece and the other is trivial. Group terms by the least dyadic
`r ≥ max(1+k+L, b)`. For `x ≠ v` the positive bound `D_r(v,x)` for that group satisfies (C15) …
The terminal time gives exponential decay … By Cauchy–Schwarz on the dyadic sum, the total
squared norm of the remaining entries of row `v` on a target set `U ⊂ 𝓑∖{v}` is at most
`C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"), in the form of `RdRestStmt`. -/
def RdTermStmt (d : ℕ) (α δ C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
      (∀ x ∈ T, 0 < b x) →
        ∀ v ∈ ballX P (SCGreen.barePath P u) 1, v ∈ T →
          ∀ U ⊆ (ballX P (SCGreen.barePath P u) 1).erase v,
            ∃ Cn : ℝ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
              ∑ x ∈ U, rdTerm P.GS T b α δ j v x ^ 2 ≤
                C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
                  ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d
                    (10 * 2 ^ k) v x +
                Cn / ((j : ℝ) + 1)

/-- **[REST-SS] The rest bound for the short–short term** `Σ_k E[ε(B_kR^s_k)(B_kR^s_k)ᵀ](v,x)`
(`rdSS`; clocks.md §5 "For the rest expand both prefix series … (C15) … For two short pieces in the
integral, time is at most `b^{-1/α}` … By Cauchy–Schwarz on the dyadic sum, the total squared norm
of the remaining entries of row `v` on a target set `U ⊂ 𝓑∖{v}` is at most
`C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"), in the form of `RdRestStmt`. -/
def RdSSStmt (d : ℕ) (α δ C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
      (∀ x ∈ T, 0 < b x) →
        ∀ v ∈ ballX P (SCGreen.barePath P u) 1, v ∈ T →
          ∀ U ⊆ (ballX P (SCGreen.barePath P u) 1).erase v,
            ∃ Cn : ℝ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
              ∑ x ∈ U, rdSS P.GS T b α δ j v x ^ 2 ≤
                C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
                  ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d
                    (10 * 2 ^ k) v x +
                Cn / ((j : ℝ) + 1)

/-- **[REST-LLS] The rest bound for the small-source long–long term**
`Σ_k E[ε(B_k(R^l_k − R^{l,+}_k))(B_kR^l_k)ᵀ](v,x) = rdLL − rdLLp` (clocks.md §5 "Split only the
source of the long product in (C9) … For the rest expand both prefix series … (C15) … For two long
pieces, if the smaller dyadic scale is `< b^{α/2}/2`, then `bt ≥ √b` and the larger piece gives
exponential decay in `√b`. In the other case the small source row in (C11) gains an arbitrarily
large inverse power of `b^{α/2}`. Choose that cutoff exponent last … the total squared norm of the
remaining entries of row `v` on a target set `U ⊂ 𝓑∖{v}` is at most
`C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"), in the form of `RdRestStmt`. -/
def RdLLsStmt (d : ℕ) (α δ A M' C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
    P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
      (∀ x ∈ T, 0 < b x) →
        ∀ v ∈ ballX P (SCGreen.barePath P u) 1, v ∈ T →
          ∀ U ⊆ (ballX P (SCGreen.barePath P u) 1).erase v,
            ∃ Cn : ℝ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
              ∑ x ∈ U, (rdLL P.GS T b α δ j v x - rdLLp P.GS T b α δ d A M' j v x) ^ 2 ≤
                C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
                  ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d
                    (10 * 2 ^ k) v x +
                Cn / ((j : ℝ) + 1)

/-- The output properties of `c11` at rate `c` and cutoff exponent `J` (verbatim the hypotheses
of `hrest` in `row_disc_of_c14_rest`, i.e. the conclusion of `C11Stmt` at `J`): the `V'`
properties and the large/small block bounds (clocks.md (C11)). A hypothesis bundle of `RdLLsNode`
only; `C11Stmt` (proved, `scclkrowsN_c11.lean`) supplies it at every `J > 0`. -/
def RdC11Out (d : ℕ) (c J A M' C11 CJ : ℝ) : Prop :=
  0 < A ∧ 0 < M' ∧ 0 ≤ C11 ∧ 0 ≤ CJ ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M' x) ∧ PotLe G d (V'fun G d A M') CJ) ∧
    ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M') ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
        blockInt G d κ x k ≤
          if IsLargeRow G d A M' k x then
            C11 * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M' k x
          else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)))

/-! ### The node propositions (what the sub-node files prove) -/

/-- **Node `rdn_c14o`**: `RdC14oStmt` for all small `δ`. -/
def RdC14oNode (d : ℕ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ C : ℝ, 0 ≤ C ∧ RdC14oStmt d δ C

/-- **Node `rdn_c14d`**: `RdC14dStmt` for all small `α`, then all small `δ`. -/
def RdC14dNode (d : ℕ) : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ C : ℝ, 0 ≤ C ∧ RdC14dStmt d α δ C

/-- **Node `rdn_term`**: `RdTermStmt` for all small `α`, then all small `δ`. -/
def RdTermNode (d : ℕ) : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ C : ℝ, 0 ≤ C ∧ RdTermStmt d α δ C

/-- **Node `rdn_ss`**: `RdSSStmt` for all small `α`, then all small `δ`. -/
def RdSSNode (d : ℕ) : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ C : ℝ, 0 ≤ C ∧ RdSSStmt d α δ C

/-- **Node `rdn_lls`**: for every rate `c > 0`, all small `α`, then a cutoff exponent `J` (chosen
**after** `α`: clocks.md §5 "Choose that cutoff exponent last"), then for every output of `c11` at
`(c, J)`, all small `δ`: `RdLLsStmt`. -/
def RdLLsNode (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ J : ℝ, 0 < J ∧ ∀ A M' C11 CJ : ℝ, RdC11Out d c J A M' C11 CJ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ RdLLsStmt d α δ A M' C

/-! ### The helper statements (optional `may_assume` of the rest nodes) -/

/-- **Helper `rdn_intwpow` [INTW-POW]: the `p_*`-moment of the interior weights** (clocks.md
§5 "For fixed lengths and times the product of the interior factors `d p_j` on both sides has
`p_*`-power sum against nominal piece masses at most `C^{k+2}`. Drop the common endpoint
requirement, sum in the forward direction on each arm and apply (C5) omitting endpoint steps"), per
piece and with the decay of (C5)'s inflation: with `ρ(Γ) = d^{|Γ|} intW(Γ) = ∏_{interior} d p_j`,
`Σ_z Σ_{Γ : x → z, |Γ| = l} d^{-l} ρ(Γ)^p ≤ C e^{-c min(τ,1) l}` for one `p > 2`. -/
def RdIntWPowStmt (d : ℕ) : Prop :=
  ∃ p c C : ℝ, 2 < p ∧ 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ l : ℕ,
        ∑ z, (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).map (fun Γ =>
          ((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l * intW G d (bDisc κ.b κ.τ) Γ) ^ p)).sum ≤
          C * Real.exp (-(c * min κ.τ 1 * l))

/-- **Helper `rdn_chain` [CHAIN-HOLDER]: the matched-chain Hölder–splice bound** (clocks.md §5
"The nominal mass of the matched paths is at most `C^{k+2}(1+r)²∏_{prefix pieces}(1+l_j)
G^H_{≤10r}(v,x)`. Indeed reverse the second arm and splice the simple pieces successively, paying
`C(1+l_j)` to append a length `l_j`. Use Hölder with `p_*, p'`"): for two chains of admissible
pieces inside `T` (all lengths fixed), the matched entry `Σ_z K₁(v,z)K₂(x,z)` raised to one
`p' ∈ (1,2)` is at most `C^{n+1} ∏(1+l_i)² G^{G[T]}_{≤ Σ l_i}(v,x)`. -/
def RdChainStmt (d : ℕ) : Prop :=
  ∃ p C : ℝ, 1 < p ∧ p < 2 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (L₁ L₂ : List (DescCfg V × ℕ)),
        (∀ q ∈ L₁ ++ L₂, RdPieceOK G d T q) → ∀ v x : V,
          (∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z) ^ p ≤
            C ^ ((L₁ ++ L₂).length + 1) * ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
              SCGreen.greenLe (restr G T) d ((L₁ ++ L₂).map Prod.snd).sum v x

/-! ### The composition (sorry-free) -/

theorem rd_sq_add_le (a c : ℝ) : (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := by
  nlinarith [sq_nonneg (a - c)]

theorem rd_sq_sub_add_le (a b c : ℝ) : (a - b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]

/-- **(C14) from its two parts**: `RdC14oStmt` and `RdC14dStmt` give `RdC14Stmt` with
`C = 2C₁ + 2C₂` (`B_rR^l_r = R^o_r + (B_rR^l_r − R^o_r)`, `(a+b)² ≤ 2a² + 2b²`). -/
theorem rd_c14_of_parts {d : ℕ} {α δ C₁ C₂ : ℝ} (hδ : 0 ≤ δ) (h1 : RdC14oStmt d δ C₁)
    (h2 : RdC14dStmt d α δ C₂) : RdC14Stmt d α δ (2 * C₁ + 2 * C₂) := by
  intro V _ _ P t u hu T b hT hbT
  obtain ⟨j₁, hj₁⟩ := h1 V P t u hu T b hT hbT
  obtain ⟨j₂, hj₂⟩ := h2 V P t u hu T b hT hbT
  refine ⟨max j₁ j₂, fun j hj f hf => ?_⟩
  have e1 := hj₁ j (le_trans (le_max_left _ _) hj) f hf
  have e2 := hj₂ j (le_trans (le_max_right _ _) hj) f hf
  have hM : (rdM P.GS T b δ j).Valid := rdM_valid (fun v => (hT.2 v).1) hδ j
  have hw : ∀ r, 0 ≤ (rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε := fun r =>
    mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r) hM.eps_nonneg
  have hpt : ∀ r z,
      (∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r) x z * f x) ^ 2 ≤
        2 * (∑ x, rdRo P.GS T b δ j r x z * f x) ^ 2 +
          2 * (∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r -
            rdRo P.GS T b δ j r) x z * f x) ^ 2 := by
    intro r z
    have hsplit : ∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r) x z * f x =
        ∑ x, rdRo P.GS T b δ j r x z * f x +
          ∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r -
            rdRo P.GS T b δ j r) x z * f x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [Matrix.sub_apply]; ring
    rw [hsplit]
    exact rd_sq_add_le _ _
  calc ∑ k ∈ range (j + 1), ∑ r ∈ (rdM P.GS T b δ j).recs k,
        (rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
          ∑ z, (∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r) x z * f x) ^ 2
      ≤ ∑ k ∈ range (j + 1), ∑ r ∈ (rdM P.GS T b δ j).recs k,
        (2 * ((rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
          ∑ z, (∑ x, rdRo P.GS T b δ j r x z * f x) ^ 2) +
         2 * ((rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
          ∑ z, (∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r -
            rdRo P.GS T b δ j r) x z * f x) ^ 2)) := by
        refine sum_le_sum fun k _ => sum_le_sum fun r _ => ?_
        have h := mul_le_mul_of_nonneg_left
          (sum_le_sum (s := (univ : Finset V)) fun z _ => hpt r z) (hw r)
        rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
        exact h.trans (le_of_eq (by ring))
    _ = 2 * ∑ k ∈ range (j + 1), ∑ r ∈ (rdM P.GS T b δ j).recs k,
          (rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
            ∑ z, (∑ x, rdRo P.GS T b δ j r x z * f x) ^ 2 +
        2 * ∑ k ∈ range (j + 1), ∑ r ∈ (rdM P.GS T b δ j).recs k,
          (rdM P.GS T b δ j).recordProb r * (rdM P.GS T b δ j).ε *
            ∑ z, (∑ x, (rdBm P.GS T b α δ j r * rdRl P.GS T b α δ j r -
              rdRo P.GS T b δ j r) x z * f x) ^ 2 := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ 2 * (C₁ * ∑ x, f x ^ 2) + 2 * (C₂ * ∑ x, f x ^ 2) := by linarith
    _ = (2 * C₁ + 2 * C₂) * ∑ x, f x ^ 2 := by ring

/-- **The rest from its three parts**: `RdTermStmt`, `RdSSStmt`, `RdLLsStmt` give `RdRestStmt`
with `C = 3(C₁ + C₂ + C₃)` (`rdRest = rdTerm − rdSS + (rdLL − rdLLp)`,
`(a − b + c)² ≤ 3(a² + b² + c²)`). -/
theorem rd_rest_of_parts {d : ℕ} {α δ A M' C₁ C₂ C₃ : ℝ} (h1 : RdTermStmt d α δ C₁)
    (h2 : RdSSStmt d α δ C₂) (h3 : RdLLsStmt d α δ A M' C₃) :
    RdRestStmt d α δ A M' (3 * (C₁ + C₂ + C₃)) := by
  intro V _ _ P t u hu T b hT hbT v hv hvT U hU
  obtain ⟨Cn₁, j₁, e₁⟩ := h1 V P t u hu T b hT hbT v hv hvT U hU
  obtain ⟨Cn₂, j₂, e₂⟩ := h2 V P t u hu T b hT hbT v hv hvT U hU
  obtain ⟨Cn₃, j₃, e₃⟩ := h3 V P t u hu T b hT hbT v hv hvT U hU
  refine ⟨3 * (Cn₁ + Cn₂ + Cn₃), max j₁ (max j₂ j₃), fun j hj => ?_⟩
  have f₁ := e₁ j (le_trans (le_max_left _ _) hj)
  have f₂ := e₂ j (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj)
  have f₃ := e₃ j (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj)
  set X := ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
    ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x
  have key : ∀ x ∈ U, rdRest P.GS T b α δ d A M' j v x ^ 2 ≤
      3 * rdTerm P.GS T b α δ j v x ^ 2 + 3 * rdSS P.GS T b α δ j v x ^ 2 +
        3 * (rdLL P.GS T b α δ j v x - rdLLp P.GS T b α δ d A M' j v x) ^ 2 := by
    intro x _
    have hid : rdRest P.GS T b α δ d A M' j v x = rdTerm P.GS T b α δ j v x -
        rdSS P.GS T b α δ j v x + (rdLL P.GS T b α δ j v x - rdLLp P.GS T b α δ d A M' j v x) := by
      unfold rdRest; ring
    rw [hid]
    exact rd_sq_sub_add_le _ _ _
  have hsum := sum_le_sum key
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have hdiv : 3 * (Cn₁ + Cn₂ + Cn₃) / ((j : ℝ) + 1) =
      3 * (Cn₁ / ((j : ℝ) + 1)) + 3 * (Cn₂ / ((j : ℝ) + 1)) + 3 * (Cn₃ / ((j : ℝ) + 1)) := by
    ring
  rw [hdiv]
  nlinarith [f₁, f₂, f₃, hsum]

/-- **`RowDiscStmt` from the plan-v2 nodes** (sorry-free): `row_disc_of_c14_rest` with `hrest`
assembled from `RdC14oNode`, `RdC14dNode`, `RdTermNode`, `RdSSNode`, `RdLLsNode`. The parameters
are chosen in the order of clocks.md §5: `α = min(α₀'s, 1/4)` (all small-`α` thresholds are fixed
before `J`), then `J` from `RdLLsNode` at `α`, then for the outputs of `c11` at `J` the
`δ = min(δ₀'s)`; constants `C₁₄ = 2C_o + 2C_d`, `C_R = 3(C_T + C_S + C_L)`. -/
theorem row_disc_of_nodes {d : ℕ} (hd : 2 ≤ d) (H_intW_sq_le : IntWSqStmt d)
    (H_c11 : C11Stmt d) (H_c12_GT : C12GTStmt d) (H_c12_act : C12ActStmt d)
    (h14o : RdC14oNode d) (h14d : RdC14dNode d) (hTm : RdTermNode d) (hSS : RdSSNode d)
    (hLL : RdLLsNode d) : RowDiscStmt d := by
  refine row_disc_of_c14_rest hd H_intW_sq_le H_c11 H_c12_GT H_c12_act ?_
  intro c hc
  obtain ⟨αL, hαL, hL⟩ := hLL c hc
  obtain ⟨αd, hαd, hD⟩ := h14d
  obtain ⟨αT, hαT, hT⟩ := hTm
  obtain ⟨αS, hαS, hS⟩ := hSS
  obtain ⟨δo, hδo0, hδo1, hO⟩ := h14o
  set α : ℝ := min (min αL αd) (min (min αT αS) (1 / 4)) with hαdef
  have hα0 : 0 < α := lt_min (lt_min hαL hαd) (lt_min (lt_min hαT hαS) (by norm_num))
  have hαL' : α ≤ αL := le_trans (min_le_left _ _) (min_le_left _ _)
  have hαd' : α ≤ αd := le_trans (min_le_left _ _) (min_le_right _ _)
  have hαT' : α ≤ αT :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hαS' : α ≤ αS :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hα4 : α ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨J, hJ, hLJ⟩ := hL α hα0 hαL'
  refine ⟨J, hJ, fun A M' C11 CJ hA hM' hC11 hCJ hV' hVcyc hblock => ?_⟩
  obtain ⟨δL, hδL0, hδL1, hLδ⟩ := hLJ A M' C11 CJ ⟨hA, hM', hC11, hCJ, hV', hVcyc, hblock⟩
  obtain ⟨δd, hδd0, hδd1, hDδ⟩ := hD α hα0 hαd'
  obtain ⟨δT, hδT0, hδT1, hTδ⟩ := hT α hα0 hαT'
  obtain ⟨δS, hδS0, hδS1, hSδ⟩ := hS α hα0 hαS'
  set δ : ℝ := min (min δL δd) (min (min δT δS) δo) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min hδL0 hδd0) (lt_min (lt_min hδT0 hδS0) hδo0)
  have hδL' : δ ≤ δL := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδd' : δ ≤ δd := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδT' : δ ≤ δT :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδS' : δ ≤ δS :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδo' : δ ≤ δo := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨Co, hCo, Ho⟩ := hO δ hδ0 hδo'
  obtain ⟨Cd, hCd, Hd⟩ := hDδ δ hδ0 hδd'
  obtain ⟨CT, hCT, HT⟩ := hTδ δ hδ0 hδT'
  obtain ⟨CS, hCS, HS⟩ := hSδ δ hδ0 hδS'
  obtain ⟨CL, hCL, HL⟩ := hLδ δ hδ0 hδL'
  exact ⟨α, δ, 2 * Co + 2 * Cd, 3 * (CT + CS + CL), hα0, by linarith, hδ0,
    le_trans hδo' hδo1, by positivity, by positivity, rd_c14_of_parts hδ0.le Ho Hd,
    rd_rest_of_parts HT HS HL⟩

end NP
end SCClkRows
end CritFPTAS
