import CritFPTAS.SCHeatDefs
import CriticalCounting.HardCore.Recursion

/-!
# SC-HEAT node `h4a` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11 (plan), §12 (this
proof). This file proves the frozen statement `CritFPTAS.SCHeat.h4a` of `SCHeatNodes.lean`
(restated verbatim below under `CritFPTAS.SCHeat.N`) from **one** of its `may_assume` entries,
`tree_rec`, taken as the explicit hypothesis `H_tree_rec` (verbatim the frozen statement of
`tree_rec`, at `α : Type`). The other two entries (`h3`, `reroot`) are not needed. It does **not**
import `SCHeatNodes`. The alias `CritFPTAS.SCHeat.h4a_proof` has the same type.

heat.md (H4): "`sup|H_v−1|≤C(1+h)^{−1/2}` … The first follows by comparing the messages in the
angle `Y(u)=artanh√u`. At the first level above fixed spins, the angles are bounded. … Iterating
the resulting scalar inequality gives `C/√h`, and a single initial row costs a constant."

## Proof
* Messages are in `[0, β]`, `β = λ_c/(1+λ_c)` (`h4a_occ_mem`: Gibbs marginals are in `[0,1]`, then
  `tree_rec` and `parOcc ≤ λ/(1+λ)`).
* Angles `Y u = am_ang (1 − p_u)` (`tanh² Y = p`, `cs_v_eq`) of the baseline messages
  (`occMsg S`) and `Y' u` of the posterior messages (`occMsg (truncPin S l β)`) satisfy the angle
  recursion `Y u = angA λ_u (Y ∘ children)` at free sites and vanish elsewhere (`h4a_ang_rec`:
  `tree_rec` and the general-alphabet copy `h4a_angA_ang` of `SCAng.angF_ang`).
* Above level `l−1` both trees have the same free sites (`truncPin` only deletes level-`(l−1)`
  sites); at level `l−1` both angles are in `[0, A₀]`. The two-boundary comparison is re-run on
  α-words (`claimA`): at a noninitial vertex at most `d` children are free (`HeatTree.branch`), so
  the zero-padding `h4a_pad` into `Fin d` (dead slots have angle `0` and `sech 0 = 1`) reduces each
  row to the modulus `SCAng.modulus_le` (`h4a_mod`); iterating gives `cs_seq c A₀ (h−1)`, which is
  `≤ K₀/√h` by `cs_seq_rate`.
* The root of degree `≤ d+1` costs a factor `d+1` (`h4a_root_lip`, from `SCAng.root_lip`).
* `|p − p*| ≤ 2|Y − Y'|` (`cs_tanh_sq_lip`) and `|H − 1| = |p − p*|/(1−p) ≤ (1+λ_c)|p − p*|`;
  the level itself (`h = 0`) uses `|p − σ| ≤ 1`.

Reused: `SCAng.modulus_le`, `SCAng.root_lip` (`SCAngSSM`); `CritFPTAS.cs_seq`, `cs_seq_bounds`,
`cs_seq_rate`, `cs_A0_pos`, `cs_v_eq`, `cs_tanh_sq_lip` (`CritSSM`); `am_ang`, `am_ang_nonneg`,
`am_ang_le`, `am_ang_one`, `am_cosh_ang_sq` (`AngularMax`); `SCRP.angA`, `SCRP.parOcc`;
`SCAn.Poisson.hcWt_pos`, `SCAn.Poisson.mem_indepSets_iff`; `CritFPTAS.lamc_pos`; the proof pattern
of `SCAng.angF_ang` and `SCAng.ssm_agree_seq`; `CriticalCounting.prod_fin_sech_getD` (the
zero-padding into `Fin d`; module `CriticalCounting.HardCore.Recursion`, already in the root's
import closure through `CritFPTAS.Reuse`); Mathlib `Fintype.equivFin`, `Equiv.prod_comp`,
`Equiv.sum_comp`, `Finset.prod_map_toList`, `Finset.prod_subset`; core `List.getD_eq_getElem?_getD`,
`List.getElem?_eq_getElem`, `List.getElem?_eq_none`, `List.getElem_map`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section H4a

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Gibbs marginals lie in `[0,1]` (positive activities on the free sites). -/
lemma h4a_marg_mem (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (x : List α) : 0 ≤ marg S lam x ∧ marg S lam x ≤ 1 := by
  have hw : ∀ I : Cfg S, 0 < wt S lam I := fun I => hcWt_pos (treeG α) hlam I
  have hne : (univ : Finset (Cfg S)).Nonempty :=
    ⟨⟨∅, (mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩⟩,
      mem_univ _⟩
  have hZ : 0 < hcZ S lam := sum_pos (fun I _ => hw I) hne
  have hind : ∀ J, 0 ≤ ind x J ∧ ind x J ≤ 1 := fun J => by
    unfold ind; split_ifs <;> norm_num
  unfold marg hcE
  constructor
  · exact div_nonneg (sum_nonneg fun I _ => mul_nonneg (hw I).le (hind _).1) hZ.le
  · rw [div_le_one hZ]
    unfold hcZ
    exact sum_le_sum fun I _ => mul_le_of_le_one_right (hw I).le (hind _).2

/-- `parOcc` at activity `λ ∈ [0, λ_c]` with inputs in `[0,1]` lies in `[0, λ_c/(1+λ_c)]`. -/
lemma h4a_parOcc_mem {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ parOcc lam p ∧ parOcc lam p ≤ lamc d / (1 + lamc d) := by
  have hlc := lamc_pos hd
  have hP0 : 0 ≤ ∏ i, (1 - p i) := prod_nonneg fun i _ => by linarith [hp1 i]
  have hP1 : ∏ i, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [hp1 i]) fun i _ => by linarith [hp0 i]
  have hx0 : 0 ≤ lam * ∏ i, (1 - p i) := mul_nonneg hl0 hP0
  have hx1 : lam * ∏ i, (1 - p i) ≤ lamc d :=
    calc lam * ∏ i, (1 - p i) ≤ lam * 1 := mul_le_mul_of_nonneg_left hP1 hl0
      _ ≤ lamc d := by linarith
  unfold parOcc
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- Messages lie in `[0, λ_c/(1+λ_c)]` (from `tree_rec`). -/
lemma h4a_occ_mem
    (hrec : ∀ (S : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ v : List α,
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v ∧ lam v ≤ lamc d) (u : List α) :
    0 ≤ occMsg S lam u ∧ occMsg S lam u ≤ lamc d / (1 + lamc d) := by
  have hlc := lamc_pos hd
  rw [hrec S lam (fun v hv => (hlam v hv).1.le) u]
  split_ifs with hu
  · refine h4a_parOcc_mem hd (hlam u hu).1.le (hlam u hu).2 _ (fun i => ?_) (fun i => ?_)
    · exact (h4a_marg_mem _ lam (fun v hv => (hlam v (mem_filter.1 hv).1).1) _).1
    · exact (h4a_marg_mem _ lam (fun v hv => (hlam v (mem_filter.1 hv).1).1) _).2
  · exact ⟨le_rfl, by positivity⟩

/-- The hard-core recursion in angles on a general alphabet (`SCAng.angF_ang` with `angA`). -/
lemma h4a_angA_ang {lam : ℝ} (hl : 0 ≤ lam) (zc : α → ℝ) (hz0 : ∀ i, 0 < zc i)
    (hz1 : ∀ i, zc i ≤ 1) {z : ℝ} (hrec : 1 / z = 1 + lam * ∏ i, zc i) :
    angA lam (fun i => am_ang (zc i)) = am_ang z := by
  unfold angA
  beta_reduce
  rw [prod_inv_distrib]
  have hC : (∏ i, Real.cosh (am_ang (zc i))) ^ 2 = (∏ i, zc i)⁻¹ := by
    rw [← prod_pow, prod_congr rfl fun i _ => am_cosh_ang_sq (hz0 i) (hz1 i)]
    simp [one_div, prod_inv_distrib]
  have hnn : 0 ≤ Real.sqrt lam * (∏ i, Real.cosh (am_ang (zc i)))⁻¹ := by
    have : 0 < ∏ i, Real.cosh (am_ang (zc i)) := prod_pos fun i _ => Real.cosh_pos _
    positivity
  have key : (Real.sqrt lam * (∏ i, Real.cosh (am_ang (zc i)))⁻¹) ^ 2 = 1 / z - 1 := by
    rw [mul_pow, Real.sq_sqrt hl, inv_pow, hC, inv_inv, hrec]
    ring
  have : Real.sqrt lam * (∏ i, Real.cosh (am_ang (zc i)))⁻¹ = Real.sqrt (1 / z - 1) := by
    rw [← key, Real.sqrt_sq hnn]
  rw [this]
  rfl

/-- **Angle recursion of the messages**: `Y_u = angA λ_u (Y ∘ children)` at a free site, and
`Y_u = 0` off the free sites, for `Y_u = am_ang (1 − p_u)`. -/
lemma h4a_ang_rec
    (hrec : ∀ (S : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ v : List α,
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v ∧ lam v ≤ lamc d) (u : List α) :
    am_ang (1 - occMsg S lam u) =
      if u ∈ S then angA (lam u) (fun i => am_ang (1 - occMsg S lam (u ++ [i]))) else 0 := by
  have hlc := lamc_pos hd
  have hr := hrec S lam (fun v hv => (hlam v hv).1.le) u
  split_ifs with hu
  · rw [if_pos hu] at hr
    have hm := fun i => h4a_occ_mem hrec hd S lam hlam (u ++ [i])
    have hβ1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hq0 : ∀ i, 0 < 1 - occMsg S lam (u ++ [i]) := fun i => by linarith [(hm i).2]
    have hq1 : ∀ i, 1 - occMsg S lam (u ++ [i]) ≤ 1 := fun i => by linarith [(hm i).1]
    symm
    refine h4a_angA_ang (hlam u hu).1.le _ hq0 hq1 ?_
    rw [hr]
    simp only [parOcc]
    have hx : 0 ≤ lam u * ∏ i, (1 - occMsg S lam (u ++ [i])) :=
      mul_nonneg (hlam u hu).1.le (prod_nonneg fun i _ => (hq0 i).le)
    set x := lam u * ∏ i, (1 - occMsg S lam (u ++ [i]))
    have h1x : 1 + x ≠ 0 := by linarith
    have e : 1 - x / (1 + x) = 1 / (1 + x) := by
      rw [eq_div_iff h1x, sub_mul, div_mul_cancel₀ x h1x]; ring
    rw [e, one_div_one_div]
  · rw [if_neg hu] at hr
    rw [hr, sub_zero, am_ang_one]

/-- Zero-padding of the values on a set `T` of at most `d` slots into `Fin d`: the list
`T.toList.map y` padded by `0` (the padding of `CriticalCounting.prod_fin_sech_getD`). -/
def h4a_pad {d : ℕ} (T : Finset α) (y : α → ℝ) (j : Fin d) : ℝ :=
  (T.toList.map y).getD j 0

/-- Dead slots have `sech 0 = 1`, so the padded `Fin d` product of `sech` is the `α` product
(reused: `CriticalCounting.prod_fin_sech_getD`, `Finset.prod_map_toList`). -/
lemma h4a_pad_prod {d : ℕ} (T : Finset α) (hT : T.card ≤ d) (y : α → ℝ)
    (hy : ∀ i ∉ T, y i = 0) :
    ∏ j : Fin d, (Real.cosh (h4a_pad T y j))⁻¹ = ∏ i, (Real.cosh (y i))⁻¹ := by
  unfold h4a_pad
  rw [CriticalCounting.prod_fin_sech_getD _ (by simpa using hT), List.map_map,
    Finset.prod_map_toList]
  exact prod_subset (subset_univ T) fun i _ hi => by simp [hy i hi]

/-- A padded slot is dead in both inputs, or carries the values of one common `α`-slot. -/
lemma h4a_pad_cases {d : ℕ} (T : Finset α) (y y' : α → ℝ) (j : Fin d) :
    (h4a_pad T y j = 0 ∧ h4a_pad T y' j = 0) ∨
      ∃ i, h4a_pad T y j = y i ∧ h4a_pad T y' j = y' i := by
  unfold h4a_pad
  by_cases h : (j : ℕ) < T.toList.length
  · have h1 : (j : ℕ) < (T.toList.map y).length := by simpa using h
    have h2 : (j : ℕ) < (T.toList.map y').length := by simpa using h
    exact Or.inr ⟨T.toList[(j : ℕ)],
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getElem_map],
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
        List.getElem_map]⟩
  · have h1 : (T.toList.map y).length ≤ j := by simpa using h
    have h2 : (T.toList.map y').length ≤ j := by simpa using h
    exact Or.inl ⟨by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, Option.getD_none],
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2, Option.getD_none]⟩

/-- **The modulus on a general alphabet**: a row with at most `d` live slots (the others have
angle `0` in both inputs) contracts as a `Fin d` row (`SCAng.modulus_le`). -/
lemma h4a_mod {d : ℕ} {c : ℝ}
    (hmod : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y y' : Fin d → ℝ, (∀ i, 0 ≤ y i) →
      (∀ i, y i ≤ am_A0 d) → (∀ i, 0 ≤ y' i) → (∀ i, y' i ≤ am_A0 d) → ∀ b : ℝ, b ≤ am_A0 d →
        (∀ i, |y i - y' i| ≤ b) →
          |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ≤ b * (1 - c * b ^ 2))
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d) (T : Finset α) (hT : T.card ≤ d)
    (y y' : α → ℝ) (hy : ∀ i ∉ T, y i = 0) (hy' : ∀ i ∉ T, y' i = 0)
    (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ am_A0 d) (h0' : ∀ i, 0 ≤ y' i)
    (h1' : ∀ i, y' i ≤ am_A0 d) {b : ℝ} (hb0 : 0 ≤ b) (hbA : b ≤ am_A0 d)
    (hyb : ∀ i, |y i - y' i| ≤ b) :
    |angA lam y - angA lam y'| ≤ b * (1 - c * b ^ 2) := by
  have hA : 0 ≤ am_A0 d := hb0.trans hbA
  have e : ∀ z : α → ℝ, (∀ i ∉ T, z i = 0) →
      angA lam z = CriticalCounting.angF lam (h4a_pad (d := d) T z) := by
    intro z hz
    unfold angA CriticalCounting.angF
    rw [h4a_pad_prod T hT z hz]
  rw [e y hy, e y' hy']
  have hc := fun j => h4a_pad_cases (d := d) T y y' j
  refine hmod lam hl0 hl _ _ (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) b hbA
    (fun j => ?_)
  · rcases hc j with ⟨ha, -⟩ | ⟨i, ha, -⟩ <;> rw [ha]
    exact h0 i
  · rcases hc j with ⟨ha, -⟩ | ⟨i, ha, -⟩ <;> rw [ha]
    exacts [hA, h1 i]
  · rcases hc j with ⟨-, ha⟩ | ⟨i, -, ha⟩ <;> rw [ha]
    exact h0' i
  · rcases hc j with ⟨-, ha⟩ | ⟨i, -, ha⟩ <;> rw [ha]
    exacts [hA, h1' i]
  · rcases hc j with ⟨ha, hb⟩ | ⟨i, ha, hb⟩ <;> rw [ha, hb]
    · simpa using hb0
    · exact hyb i

/-- **Root rows of any degree on a general alphabet** (`SCAng.root_lip` via `Fintype.equivFin`). -/
lemma h4a_root_lip {lam : ℝ} (hl0 : 0 ≤ lam) (z z' : α → ℝ) :
    |angA lam z - angA lam z'| ≤ ∑ i, |z i - z' i| := by
  have h : ∀ w : α → ℝ,
      angA lam w = CriticalCounting.angF lam (fun j => w ((Fintype.equivFin α).symm j)) := by
    intro w
    unfold angA CriticalCounting.angF
    congr 2
    exact (Equiv.prod_comp (Fintype.equivFin α).symm (fun i => (Real.cosh (w i))⁻¹)).symm
  rw [h z, h z']
  refine (root_lip hl0 _ _).trans (le_of_eq ?_)
  exact Equiv.sum_comp (Fintype.equivFin α).symm (fun i => |z i - z' i|)

/-- `a/√m ≤ C/√(1+h)` when `1 + h ≤ 4m` and `2a ≤ C`. -/
lemma h4a_sqrt_aux {a C m h : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hh : 0 ≤ h) (hmh : 1 + h ≤ 4 * m)
    (haC : 2 * a ≤ C) : a / Real.sqrt m ≤ C / Real.sqrt (1 + h) := by
  have h1 : 0 < Real.sqrt (1 + h) := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have h2 : Real.sqrt (1 + h) ≤ 2 * Real.sqrt m := by
    calc Real.sqrt (1 + h) ≤ Real.sqrt (4 * m) := Real.sqrt_le_sqrt hmh
      _ = 2 * Real.sqrt m := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  rw [div_le_div_iff₀ h3 h1]
  have h4 := mul_le_mul_of_nonneg_left h2 ha
  have h5 := mul_le_mul_of_nonneg_right haC h3.le
  nlinarith

end H4a

set_option linter.unusedVariables false in
/-- **(H4), first bound** (node `h4a`; verbatim restatement of the frozen statement), from the
frozen statement `tree_rec` (hypothesis `H_tree_rec`, at `α : Type`). heat.md (H4):
"`sup|H_v−1|≤C(1+h)^{−1/2}` … The first follows by comparing the messages in the angle
`Y(u)=artanh√u`. At the first level above fixed spins, the angles are bounded. For any noninitial
update integrated on the segment between the two input tuples, the sum of the absolute derivatives
is at most `1−c max_i|ΔY_i|²` by the integrated deficit in (F4). Iterating the resulting scalar
inequality gives `C/√h`, and a single initial row costs a constant." Here `h = l − |v|` is the
remaining distance to the observation level. -/
theorem h4a
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
        β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
          |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)) := by
  obtain ⟨c, hc, hcA, hmod⟩ := modulus_le hd
  have hA := cs_A0_pos hd
  have hlc := lamc_pos hd
  have hbnd := cs_seq_bounds hc hA hcA
  obtain ⟨K₀, hK0, hrate⟩ : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      ∀ R : ℕ, cs_seq c (am_A0 d) R ≤ K₀ / Real.sqrt (R + 1) :=
    ⟨_, Real.sqrt_nonneg _, cs_seq_rate hc hA hcA⟩
  have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hCnn : 0 ≤ 1 + 4 * ((d : ℝ) + 1) * K₀ := by
    have : 0 ≤ 4 * ((d : ℝ) + 1) * K₀ := mul_nonneg (by linarith) hK0
    linarith
  refine ⟨(1 + lamc d) * (1 + 4 * ((d : ℝ) + 1) * K₀), mul_nonneg (by linarith) hCnn, ?_⟩
  intro α _ _ S lam hT l β hβ v hv hvl
  have hrec := @H_tree_rec α _ _
  have hlam : ∀ u ∈ S, 0 < lam u ∧ lam u ≤ lamc d := fun u hu =>
    ⟨lt_of_lt_of_le hlo (hT.lam_lo u hu), hT.lam_hi u hu⟩
  obtain ⟨T', hT'def⟩ : ∃ T' : Finset (List α), T' = truncPin S l β := ⟨_, rfl⟩
  have hT'S : T' ⊆ S := fun u hu => by
    rw [hT'def] at hu; exact (mem_filter.1 (mem_filter.1 hu).1).1
  have hlam' : ∀ u ∈ T', 0 < lam u ∧ lam u ≤ lamc d := fun u hu => hlam u (hT'S hu)
  -- above level `l − 1` the posterior tree has the same free sites
  have hmemT' : ∀ u : List α, u.length + 1 < l → u ∈ S → u ∈ T' := by
    intro u hu h
    rw [hT'def]
    simp only [truncPin, mem_filter]
    refine ⟨⟨h, by omega⟩, fun s hs heq => ?_⟩
    have hsl : s.length = l := (mem_filter.1 (hβ hs)).2
    have := congrArg List.length heq
    rw [List.length_dropLast] at this
    omega
  -- the two angle trees
  obtain ⟨Y, hYdef⟩ : ∃ Y : List α → ℝ, ∀ u, Y u = am_ang (1 - occMsg S lam u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y : List α → ℝ, ∀ u, Y u = am_ang (1 - occMsg T' lam u) :=
    ⟨_, fun _ => rfl⟩
  have hYrec : ∀ u, Y u = if u ∈ S then angA (lam u) (fun i => Y (u ++ [i])) else 0 := by
    intro u; rw [hYdef u, h4a_ang_rec hrec hd S lam hlam u]; simp only [← hYdef]
  have hY'rec : ∀ u, Y' u = if u ∈ T' then angA (lam u) (fun i => Y' (u ++ [i])) else 0 := by
    intro u; rw [hY'def u, h4a_ang_rec hrec hd T' lam hlam' u]; simp only [← hY'def]
  have hrange : ∀ (S₀ : Finset (List α)), (∀ u ∈ S₀, 0 < lam u ∧ lam u ≤ lamc d) → ∀ u,
      0 ≤ am_ang (1 - occMsg S₀ lam u) ∧ am_ang (1 - occMsg S₀ lam u) ≤ am_A0 d := by
    intro S₀ hS₀ u
    refine ⟨am_ang_nonneg _, am_ang_le hd ?_⟩
    have := (h4a_occ_mem hrec hd S₀ lam hS₀ u).2
    have e : 1 / (1 + lamc d) = 1 - lamc d / (1 + lamc d) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self (by linarith : (1 + lamc d) ≠ 0)]
    rw [e]; linarith
  have hYr : ∀ u, 0 ≤ Y u ∧ Y u ≤ am_A0 d := fun u => by rw [hYdef]; exact hrange S hlam u
  have hY'r : ∀ u, 0 ≤ Y' u ∧ Y' u ≤ am_A0 d := fun u => by rw [hY'def]; exact hrange T' hlam' u
  -- Claim A: noninitial vertices, iterated modulus
  have claimA : ∀ n : ℕ, ∀ u : List α, (n = 0 ∨ u ≠ []) → u.length + n + 1 = l →
      |Y u - Y' u| ≤ cs_seq c (am_A0 d) n := by
    intro n
    induction n with
    | zero =>
      intro u _ _
      have h1 := hYr u
      have h2 := hY'r u
      show |Y u - Y' u| ≤ am_A0 d
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | succ n ih =>
      intro u hu hlen
      have hune : u ≠ [] := hu.resolve_left (Nat.succ_ne_zero n)
      have hb := hbnd n
      by_cases huS : u ∈ S
      · have huT : u ∈ T' := hmemT' u (by omega) huS
        rw [hYrec u, if_pos huS, hY'rec u, if_pos huT]
        show _ ≤ cs_seq c (am_A0 d) n * (1 - c * cs_seq c (am_A0 d) n ^ 2)
        refine h4a_mod hmod (hlam u huS).1.le (hlam u huS).2
          (univ.filter (fun i => u ++ [i] ∈ S)) (hT.branch u hune) _ _ (fun i hi => ?_)
          (fun i hi => ?_) (fun i => (hYr _).1) (fun i => (hYr _).2) (fun i => (hY'r _).1)
          (fun i => (hY'r _).2) hb.1 hb.2.1 (fun i => ih _ (Or.inr (by simp)) (by
            rw [List.length_append, List.length_singleton]; omega))
        · have : u ++ [i] ∉ S := by simpa using hi
          rw [hYrec, if_neg this]
        · have : u ++ [i] ∉ T' := fun h => by
            simp only [mem_filter, mem_univ, true_and] at hi
            exact hi (hT'S h)
          rw [hY'rec, if_neg this]
      · have huT : u ∉ T' := fun h => huS (hT'S h)
        rw [hYrec u, if_neg huS, hY'rec u, if_neg huT, sub_zero, abs_zero]
        exact (hbnd (n + 1)).1
  -- Claim B: the root, of degree at most `d + 1`
  have claimB : ([] : List α) ∈ S → 2 ≤ l →
      |Y [] - Y' []| ≤ ((d : ℝ) + 1) * cs_seq c (am_A0 d) (l - 2) := by
    intro h0 hl2
    have h0T : ([] : List α) ∈ T' := hmemT' [] (by simp; omega) h0
    rw [hYrec [], if_pos h0, hY'rec [], if_pos h0T]
    refine (h4a_root_lip (hlam [] h0).1.le _ _).trans ?_
    calc ∑ i, |Y ([] ++ [i]) - Y' ([] ++ [i])| ≤ ∑ _i : α, cs_seq c (am_A0 d) (l - 2) :=
          sum_le_sum fun i _ => claimA (l - 2) _ (Or.inr (by simp)) (by simp; omega)
      _ = (Fintype.card α : ℝ) * cs_seq c (am_A0 d) (l - 2) := by simp
      _ ≤ ((d : ℝ) + 1) * cs_seq c (am_A0 d) (l - 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hT.card_le) (hbnd _).1
  -- from messages to `H`
  have hp := h4a_occ_mem hrec hd S lam hlam v
  have hβ1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hq0 : 0 < 1 - occMsg S lam v := by linarith [hp.2]
  have hM : 1 ≤ (1 + lamc d) * (1 - occMsg S lam v) := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + lamc d)).1 hp.2
    nlinarith
  have hH : |Hrat S lam l β v - 1| ≤
      (1 + lamc d) * |occMsg S lam v - postMsg S lam l β v| := by
    unfold Hrat
    rw [div_sub_one hq0.ne', abs_div, abs_of_pos hq0, div_le_iff₀ hq0,
      show 1 - postMsg S lam l β v - (1 - occMsg S lam v) =
        occMsg S lam v - postMsg S lam l β v by ring]
    nlinarith [mul_nonneg (abs_nonneg (occMsg S lam v - postMsg S lam l β v)) (sub_nonneg.2 hM)]
  have hC1 : 0 ≤ 1 + lamc d := by linarith
  rcases Nat.lt_or_ge v.length l with hlt | hge
  · -- `h ≥ 1`: compare the angles
    have hQ : postMsg S lam l β v = occMsg T' lam v := by
      unfold postMsg; rw [if_neg (by omega), hT'def]
    have hpT := h4a_occ_mem hrec hd T' lam hlam' v
    have hPY : occMsg S lam v = Real.tanh (Y v) ^ 2 := by
      have := cs_v_eq hq0 (by linarith [hp.1])
      rw [hYdef]; linarith
    have hQY : occMsg T' lam v = Real.tanh (Y' v) ^ 2 := by
      have := cs_v_eq (v := 1 - occMsg T' lam v) (by linarith [hpT.2]) (by linarith [hpT.1])
      rw [hY'def]; linarith
    have hPQ : |occMsg S lam v - postMsg S lam l β v| ≤ 2 * |Y v - Y' v| := by
      rw [hQ, hPY, hQY]; exact cs_tanh_sq_lip _ _
    by_cases hcase : l - 1 - v.length = 0 ∨ v ≠ []
    · -- noninitial vertex (or the level just above the data)
      set n := l - 1 - v.length with hn
      have hlen : v.length + n + 1 = l := by omega
      have hY := (claimA n v hcase hlen).trans (hrate n)
      have hcast : ((l - v.length : ℕ) : ℝ) = (n : ℝ) + 1 := by
        rw [show l - v.length = n + 1 by omega]; push_cast; ring
      rw [hcast]
      calc |Hrat S lam l β v - 1| ≤ (1 + lamc d) * (2 * (K₀ / Real.sqrt (n + 1))) := by
            refine hH.trans (mul_le_mul_of_nonneg_left (hPQ.trans ?_) hC1)
            linarith
        _ = ((1 + lamc d) * 2 * K₀) / Real.sqrt (n + 1) := by ring
        _ ≤ _ := h4a_sqrt_aux (by positivity) (by positivity) (by positivity) (by linarith)
            (by nlinarith [mul_nonneg hC1 (mul_nonneg hd1 hK0)])
    · -- the root, `h = l ≥ 2`
      simp only [not_or, ne_eq, not_not] at hcase
      obtain ⟨hn0, hv0⟩ := hcase
      subst hv0
      have hl2 : 2 ≤ l := by simp at hn0; omega
      have hY := (claimB hv hl2).trans
        (mul_le_mul_of_nonneg_left (hrate (l - 2)) (by linarith))
      have hcast : (((l - 2 : ℕ) : ℝ) + 1) = (l : ℝ) - 1 := by
        rw [Nat.cast_sub hl2]; push_cast; ring
      rw [hcast] at hY
      have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl2
      have hcast2 : ((l - ([] : List α).length : ℕ) : ℝ) = (l : ℝ) := by simp
      rw [hcast2]
      calc |Hrat S lam l β [] - 1|
          ≤ (1 + lamc d) * (2 * (((d : ℝ) + 1) * (K₀ / Real.sqrt ((l : ℝ) - 1)))) := by
            refine hH.trans (mul_le_mul_of_nonneg_left (hPQ.trans ?_) hC1)
            linarith
        _ = ((1 + lamc d) * 2 * ((d : ℝ) + 1) * K₀) / Real.sqrt ((l : ℝ) - 1) := by ring
        _ ≤ _ := h4a_sqrt_aux (by positivity) (by linarith) (by positivity) (by linarith)
            (by nlinarith [mul_nonneg hC1 (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 1) hK0)])
  · -- `h = 0`: the observation level itself
    have hvl' : v.length = l := le_antisymm hvl hge
    have hQ : postMsg S lam l β v = ind v β := by unfold postMsg; rw [if_pos hvl']
    have hPQ : |occMsg S lam v - postMsg S lam l β v| ≤ 1 := by
      rw [hQ, abs_le]; unfold ind; split_ifs <;> constructor <;> linarith [hp.1, hp.2]
    have hcast : ((l - v.length : ℕ) : ℝ) = 0 := by rw [hvl', Nat.sub_self]; simp
    rw [hcast, add_zero, Real.sqrt_one, div_one]
    calc |Hrat S lam l β v - 1| ≤ (1 + lamc d) * 1 :=
          hH.trans (mul_le_mul_of_nonneg_left hPQ hC1)
      _ ≤ (1 + lamc d) * (1 + 4 * ((d : ℝ) + 1) * K₀) := by
          refine mul_le_mul_of_nonneg_left ?_ hC1
          have : 0 ≤ 4 * ((d : ℝ) + 1) * K₀ := mul_nonneg (by linarith) hK0
          linarith

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

set_option linter.unusedVariables false in
/-- **(H4), first bound**: alias of `N.h4a` under the name requested by the prover task
(`CritFPTAS.SCHeat.h4a_proof`), with the same type: the frozen statement of `h4a` from the frozen
statement of `tree_rec` (hypothesis `H_tree_rec`, at `α : Type`). -/
theorem h4a_proof
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
        β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
          |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)) :=
  N.h4a H_tree_rec hd hlo

end CritFPTAS.SCHeat
