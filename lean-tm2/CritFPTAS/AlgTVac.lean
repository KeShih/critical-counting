import CritFPTAS.AlgTSpec

/-!
# Algorithm layer v2, part 5: non-vacuity of the specifications

Every v2 specification is refuted for the trivial procedures (constants are quantified before the
inputs, so the refutations pick inputs after `C`).  `CompressSpecT` and `ContactIntSpecT` quantify
over fixed table constants `(a, CJ, k₀)` before `C`; the refutations use `(1, 0, 0)`, which the
empty table has (`tabConst_empty`), and the known states used have radius `ρ = 1`.

* `not_compressSpecT_id` — the identity violates the size bound (the bound does not depend on the
  input; padded inputs exceed `5^C` on the empty table).
* `not_compressSpecT_zero` — the zero procedure violates the level-`0` error bound on `δ_∅`.
* `not_linOracleSpecT_zero` — the zero procedure is not within `1/2` of the optimum of the root
  objective (`optT ≥ 1`, attained by the unit data `u = v = 1` in `ℝ`).  The exact real optimizer
  is excluded by type (the output must be a rational `MixRepT`).  The identity does not typecheck.
* `not_contactIntSpecT_zero` — the zero objectives are not within `1/2` of (A5): two admissible
  states differing by `(0, δ_∅)` have (A5) values at the level-`0` slice of the reading `δ_∅`
  differing by `2·loss(0, δ_∅) ≥ 2` (`a5Snd_shift`, `loss_zero_rootInd_ge`).
* `not_dampSpecT_one` — the constant `D⁺ = 1` violates the sandwich on the one-vertex problem
  (`cycleSum = 0`, so `D⁺ ≤ 1/2` at `n = 1`).  The constant `D⁺ = 0` is refuted on a triangle in
  `AlgTVacDamp` (`AlgTVacTri.not_dampSpecT_zero`).  `DampSpecT` (with its bit-length clause) is
  satisfied by the explicit rounding `dampRound` (`dampSpecT_dampRound`).

`LinOracleSpecT` is satisfiable: `LOT.linOracleSpecT_linOracleMin` (`LinOracleT.lean`, 2026-12-23), a
noncomputable minimal-size witness. The polynomial-time oracle of algorithm.md §4.1 (ellipsoid with
rational precision) is still open (inventory SDP-PREC / LINORACLE-COMPUTABLE). Satisfiability of
`CompressSpecT` and `ContactIntSpecT` is the open mathematics (integration.md §5, §4); see
ALGT-design.md §4.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

namespace AlgTVac

variable {d : ℕ}

/-- The empty table satisfies every table bound with `K = Ns = mm = B = 0`. -/
theorem tabBound_empty (V : Type*) : TabBound (PublicTable.empty V d) 0 0 0 0 :=
  ⟨le_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem tabW_zero : tabW d 0 0 0 0 = 1 := by simp [tabW]

/-- **The identity is not a compression**: its output size is the input size, while the bound is
fixed before the input. -/
theorem not_compressSpecT_id (hd : 2 ≤ d) :
    ¬ CompressSpecT hd (fun _ _ _ _ _ _ m _ => m) := by
  intro hspec
  obtain ⟨C, hC⟩ := hspec 1 0 0 one_pos le_rfl
  obtain ⟨-, -, hsize, -⟩ := hC Unit (trivProblem d) (PublicTable.empty Unit d) 0
    (MixRepT.padded (5 ^ C + 1)) 1 one_pos (tabConst_empty Unit 1 le_rfl 0)
    (MixRepT.padded_admissible _)
    (by rw [MixRepT.padded_gauge]; norm_num)
  have h := hsize 0 0 0 0 (tabBound_empty Unit)
  have h1 : (MixRepT.padded (5 ^ C + 1) : MixRepT Unit d).len ≤
      (MixRepT.padded (5 ^ C + 1) : MixRepT Unit d).size := MixRepT.len_le_size _
  have h3 : (MixRepT.padded (5 ^ C + 1) : MixRepT Unit d).len = 5 ^ C + 1 := rfl
  rw [tabW_zero] at h
  simp only [inv_one, Nat.ceil_one, Fintype.card_unit] at h
  have h5 : (1 + 1 + 0 + 1 + 2 : ℕ) ^ C = 5 ^ C := rfl
  omega

/-- **The zero procedure is not a compression**: it violates the level-`0` error bound on `δ_∅`. -/
theorem not_compressSpecT_zero (hd : 2 ≤ d) :
    ¬ CompressSpecT hd (fun _ _ _ _ _ _ _ _ => MixRepT.zero) := by
  intro hspec
  obtain ⟨C, hC⟩ := hspec 1 0 0 one_pos le_rfl
  obtain ⟨-, -, -, herr⟩ := hC Unit (trivProblem d) (PublicTable.empty Unit d) 0
    (MixRepT.single 1 CPRepT.rootRep) (1 / 2) (by norm_num) (tabConst_empty Unit 1 le_rfl 0)
    (MixRepT.single_admissible 1 CPRepT.rootRep_admissible)
    (by rw [MixRepT.gauge_single]; norm_num)
  rw [levelNormSq_zero_eq hd, MixRepT.eval_zero, sub_zero, MixRepT.eval_single,
    CPRepT.eval_rootRep] at herr
  simp only [Rat.cast_one, one_smul, rootInd, ↓reduceIte] at herr
  norm_num at herr

/-- The root objective has optimum `≥ 1` at level `0`. -/
theorem one_le_optT_rootObj (V : Type*) [DecidableEq V] :
    (1 : ℝ) ≤ (ObjRepT.rootObj : ObjRepT V d).optT 0 := by
  have hU : UnitData (1 : ℝ) 1 (fun _ : TKey V d => (0 : ℝ →L[ℝ] ℝ)) :=
    ⟨by simp, by simp, fun _ => by simp⟩
  have h := (ObjRepT.rootObj : ObjRepT V d).le_optT 0
    ((ObjRepT.rootObj : ObjRepT V d).valT_mem_unitVals 0 hU)
  rwa [ObjRepT.valT_rootObj_zero, real_inner_self_eq_norm_sq, norm_one, one_pow] at h

/-- **The zero procedure is not a linear oracle.** -/
theorem not_linOracleSpecT_zero : ¬ LinOracleSpecT (d := d) (fun _ _ _ _ _ _ => MixRepT.zero) := by
  rintro ⟨C, hC⟩
  obtain ⟨-, -, hopt, -⟩ := hC Unit ObjRepT.rootObj 0 (1 / 2) (by norm_num)
  have h1 := one_le_optT_rootObj (d := d) Unit
  have h0 : (ObjRepT.rootObj : ObjRepT Unit d).valRep 0 MixRepT.zero = 0 :=
    Fin.sum_univ_zero _
  rw [h0] at hopt
  have : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [this] at hopt
  linarith

/-- The level-`0` slice of `δ_∅` is `δ_∅`. -/
theorem slice_zero_rootInd : slice 0 (rootInd d) = rootInd d := by
  funext t w
  simp only [slice_apply, rootInd]
  split_ifs <;> rfl

/-- The one-level representation `δ_∅` evaluates to `δ_∅`. -/
theorem eval_rootL (P : DirectedProblem Unit d) (tabs : ℕ → PublicTable Unit d) :
    LRep.eval P tabs (fun _ : Fin 1 => MixRepT.single 1 (CPRepT.rootRep : CPRepT Unit d)) =
      rootInd d := by
  funext t w
  simp only [LRep.eval]
  split_ifs with ht
  · have ht0 : t = 0 := by omega
    subst ht0
    rw [MixRepT.eval_single, CPRepT.eval_rootRep]
    simp
  · simp [rootInd, show t ≠ 0 by omega]

/-- **The zero procedure is not a contact integrator.** -/
theorem not_contactIntSpecT_zero (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) :
    ¬ ContactIntSpecT hd tab (fun _ _ _ _ _ _ _ _ _ => (ObjRepT.zero, ObjRepT.zero)) := by
  intro hspec
  obtain ⟨C, hC⟩ := hspec 1 0 0 one_pos le_rfl
  set P := trivProblem d
  set tabs : ℕ → PublicTable Unit d := fun _ => PublicTable.empty Unit d
  set c : CPRepT Unit d := CPRepT.rootRep
  have hU := c.unitData CPRepT.rootRep_admissible
  have hread : readFn P (tabs 0) (ratVec c.u) (ratVec c.v) c.ops = rootInd d :=
    CPRepT.eval_rootRep P (tabs 0)
  set x0 : LPair Unit d 1 := (LRep.zero, LRep.zero)
  set x1 : LPair Unit d 1 := (LRep.zero, fun _ => MixRepT.single 1 c)
  have hx1 : x1.2.Adm := fun _ => MixRepT.single_admissible 1 CPRepT.rootRep_admissible
  have hx0 : x0.2.Adm := LRep.good_zero.adm
  have htc : ∀ t', TabConst 1 0 0 (tabs t') := fun _ => tabConst_empty Unit 1 le_rfl 0
  have hg0 : ∀ t' : Fin 1, (x0.1 t').gauge ≤ ((1 : ℕ) : ℚ) ∧ (x0.2 t').gauge ≤ ((1 : ℕ) : ℚ) :=
    fun _ => ⟨by simp [x0, LRep.zero], by simp [x0, LRep.zero]⟩
  have hg1 : ∀ t' : Fin 1, (x1.1 t').gauge ≤ ((1 : ℕ) : ℚ) ∧ (x1.2 t').gauge ≤ ((1 : ℕ) : ℚ) :=
    fun _ => ⟨by simp [x1, LRep.zero], by simp [x1, MixRepT.gauge_single]⟩
  obtain ⟨h0, -⟩ := hC Unit P tabs 1 x0 0 (1 / 2) 1 (by norm_num) htc LRep.good_zero.adm hx0 hg0
  obtain ⟨h1, -⟩ := hC Unit P tabs 1 x1 0 (1 / 2) 1 (by norm_num) htc LRep.good_zero.adm hx1 hg1
  have e0 := (h0 _ _ _ _ hU).2
  have e1 := (h1 _ _ _ _ hU).2
  rw [hread, slice_zero_rootInd, ObjRepT.valT_zero, zero_sub, abs_neg] at e0 e1
  have hev0 : evalPairL P tabs x0 = 0 := by simp [evalPairL, x0]
  have hev1 : evalPairL P tabs x1 = (0, (1 : ℝ) • rootInd d) := by
    simp only [evalPairL, x1, LRep.eval_zero, one_smul]
    rw [eval_rootL]
  rw [hev0] at e0
  rw [hev1] at e1
  have hshift := a5Snd_shift hd P (P.tableFactor tab) 1
  have hloss := loss_zero_rootInd_ge hd P (P.tableFactor tab)
  have hhalf : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at e0 e1
  have h2 := abs_le.1 e0
  have h3 := abs_le.1 e1
  linarith

/-- The cycle sum vanishes on the one-vertex problem (no edges). -/
theorem cycleSum_trivProblem : cycleSum (trivProblem d).GS d () = 0 := by
  unfold cycleSum
  have : (Finset.univ.filter ((trivProblem d).GS.Adj ())) = ∅ := by
    ext u
    simp [DirectedProblem.GS, trivProblem]
  rw [this, Finset.sum_empty, mul_zero]

/-- **The constant `D⁺ = 1` is not a damping procedure.** -/
theorem not_dampSpecT_one : ¬ DampSpecT (d := d) (fun _ _ _ _ _ _ => 1) := by
  rintro ⟨C, h⟩
  have h1 := ((h Unit (trivProblem d) 1 (by simp [trivProblem])).1 ()).2
  rw [cycleSum_trivProblem] at h1
  have h2 := h1.trans (min_le_right _ _)
  norm_num at h2

end AlgTVac

end CritFPTAS
