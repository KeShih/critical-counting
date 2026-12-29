import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsFinal
import CritFPTAS.SCGreenSplice

/-!
# SIB-MAJ node `arm_cost` ([ARM-COST]): proof of `ArmCostStmt d`

Frozen statement: `SCClkSibMajNodes.lean:91` (`N.arm_cost`), conclusion `ArmCostStmt d`
(`SCClkSibMajDefs.lean:1991`), inputs `H_rfp : RootFailPotStmt d` and `H_rcp : RootContactPotStmt d`.
Sources: `paper/parts/pathpairs.tex:47-55` ((armcost)); `paper/parts/exterior.tex` Lemma `rootcost`.
Reused: `sib_potLe_add`, `sib_unifRem_add`, `restr_le`, `SCClkRows.N.rootFailCur_unifRem`,
`SCClkRows.N.rootContactCur_unifRem`, `rootFailCur_unifRem_head`, `rootFailCur_unifRem_bFail_nonneg`,
`rootcost_fixed_unifRem_smul`, `rootcost_fixed_unifRem_mono`, `SCGreen.greenLe_mono_graph`,
`SCGreen.greenLe_nonneg`, `Walks.greenFn_nonneg`, `s1_remSum_mono`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

section helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `1{¬ armPass} ≤ S^{D'} (b_{2S^D} + Σ_{y ∈ rootsOf \ {i}} G^H_{≤S^D})`, yielding the three-term
majorant for `armCost` (`paper/parts/pathpairs.tex:47-55`). -/
private lemma armCost_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (C₁ D D' : ℕ) (i : V) {S : ℕ} (hS : 2 ≤ S) :
    armCost G T d C₁ D D' i S ≤
      (S : ℝ) ^ D' * (∑ x, SCGreen.greenLe G d S i x * bFail G d (2 * S ^ D) x) +
      (S : ℝ) ^ D' * (∑ x, SCGreen.greenLe (restr G T) d S i x *
        ∑ y ∈ (rootsOf G T).erase i, SCGreen.greenLe (restr G T) d (S ^ D) x y) +
      ∑ x, SCGreen.greenLe G d S i x * bFail G d (S + armR C₁ S) x := by
  classical
  have hSpos : (0 : ℝ) < (S : ℝ) ^ D' := pow_pos (by exact_mod_cast (by omega : 0 < S)) D'
  have hind : ∀ x : V, (if armPass G T d i S D D' x then (0 : ℝ) else 1) ≤
      (S : ℝ) ^ D' * bFail G d (2 * S ^ D) x +
      (S : ℝ) ^ D' * ∑ y ∈ (rootsOf G T).erase i, SCGreen.greenLe (restr G T) d (S ^ D) x y := by
    intro x
    have hb0 : 0 ≤ bFail G d (2 * S ^ D) x :=
      rootFailCur_unifRem_bFail_nonneg G hd hdeg (2 * S ^ D) x
    have hc0 : 0 ≤ ∑ y ∈ (rootsOf G T).erase i, SCGreen.greenLe (restr G T) d (S ^ D) x y :=
      sum_nonneg fun y _ => SCGreen.greenLe_nonneg _ _ _ _ _
    by_cases hp : armPass G T d i S D D' x
    · rw [if_pos hp]; positivity
    · rw [if_neg hp]
      unfold armPass ArmVtxPass at hp
      rw [not_and_or, not_le, not_le] at hp
      rcases hp with hlt | hlt
      · have h1 : 1 ≤ bFail G d (2 * S ^ D) x * (S : ℝ) ^ D' :=
          (inv_le_iff_one_le_mul₀ hSpos).1 hlt.le
        linarith [mul_nonneg hSpos.le hc0]
      · have h1 : 1 ≤ (∑ y ∈ (rootsOf G T).erase i, SCGreen.greenLe (restr G T) d (S ^ D) x y) *
            (S : ℝ) ^ D' :=
          (inv_le_iff_one_le_mul₀ hSpos).1 hlt.le
        linarith [mul_nonneg hSpos.le hb0]
  have hfirst : ∑ x, SCGreen.greenLe (restr G T) d S i x *
        (if armPass G T d i S D D' x then (0 : ℝ) else 1) ≤
      (S : ℝ) ^ D' * (∑ x, SCGreen.greenLe G d S i x * bFail G d (2 * S ^ D) x) +
      (S : ℝ) ^ D' * (∑ x, SCGreen.greenLe (restr G T) d S i x *
        ∑ y ∈ (rootsOf G T).erase i, SCGreen.greenLe (restr G T) d (S ^ D) x y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hb0 : 0 ≤ bFail G d (2 * S ^ D) x :=
      rootFailCur_unifRem_bFail_nonneg G hd hdeg (2 * S ^ D) x
    have hg0 : 0 ≤ SCGreen.greenLe (restr G T) d S i x := SCGreen.greenLe_nonneg _ _ _ _ _
    have hgm : SCGreen.greenLe (restr G T) d S i x ≤ SCGreen.greenLe G d S i x :=
      SCGreen.greenLe_mono_graph (restr_le G T) S i x
    have h1 := mul_le_mul_of_nonneg_left (hind x) hg0
    have h2 : (S : ℝ) ^ D' * (SCGreen.greenLe (restr G T) d S i x * bFail G d (2 * S ^ D) x) ≤
        (S : ℝ) ^ D' * (SCGreen.greenLe G d S i x * bFail G d (2 * S ^ D) x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgm hb0) hSpos.le
    linarith
  unfold armCost
  linarith

/-- For `T = V \ {v}`, `rootsOf G T = N(v)`. -/
private lemma rootsOf_erase_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    rootsOf G (univ.erase v) = univ.filter (G.Adj v) := by
  classical
  ext x
  simp only [rootsOf, mem_filter, mem_erase, mem_univ, and_true, true_and]
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have hyv : y = v := by by_contra h; exact hy h
    subst hyv
    exact hxy.symm
  · intro hvx
    exact ⟨(G.ne_of_adj hvx).symm, v, fun h => h rfl, hvx.symm⟩

/-- In the changing exterior, `restr P.GS (extV P l) ≤ exH P l`. -/
private lemma restr_extV_le_exH {d : ℕ} (P : DirectedProblem V d) (l : List V) :
    restr P.GS (extV P l) ≤ SCForest.exH P l := fun _ _ h =>
  ⟨h.1, (mem_sdiff.1 h.2.1).2, (mem_sdiff.1 h.2.2).2⟩

/-- In the changing exterior, `rootsOf P.GS (extV P l) = exX P l`. -/
private lemma rootsOf_extV_eq_exX {d : ℕ} (P : DirectedProblem V d) (l : List V) :
    rootsOf P.GS (extV P l) = SCForest.exX P l := by
  classical
  ext x
  simp only [rootsOf, extV, SCForest.exX, SCForest.extRoots, mem_filter, mem_sdiff,
    mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, hxl⟩, y, hy, hxy⟩
    refine ⟨hxl, y, ?_, hxy.symm⟩
    by_contra hyl
    exact hy ⟨hxy.2.2, hyl⟩
  · rintro ⟨hxl, y, hyl, hyx⟩
    exact ⟨⟨hyx.2.2, hxl⟩, y, fun h => h.2 hyl, hyx.symm⟩

/-- On a bare-live word, the exterior neighbours of the current pivot are `curRoots`. -/
private lemma extV_filter_adj_eq_curRoots {d : ℕ} (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    {bs : BareState V} (hbs : P.bareRun w = some bs) :
    (extV P (SCGreen.barePath P w)).filter (P.GS.Adj bs.cur) =
      curRoots P (SCGreen.barePath P w) := by
  classical
  have hhead := rootFailCur_unifRem_head P w bs hbs
  have hcur_mem : bs.cur ∈ (SCGreen.barePath P w).toFinset :=
    List.mem_toFinset.2 (List.mem_of_head? hhead)
  ext i
  simp only [extV, curRoots, SCForest.exX, SCForest.extRoots, mem_filter, mem_sdiff,
    mem_univ, true_and, hhead, Option.mem_def, Option.some.injEq]
  constructor
  · rintro ⟨⟨_, hil⟩, hadj⟩
    exact ⟨⟨hil, bs.cur, hcur_mem, hadj⟩, bs.cur, rfl, hadj⟩
  · rintro ⟨⟨hil, _⟩, v, hv, hadj⟩
    subst hv
    exact ⟨⟨hadj.2.2, hil⟩, hadj⟩

/-- Pointwise monotonicity of `PotLe`. -/
private lemma potLe_of_le {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {f g : V → ℝ} {K : ℝ}
    (hfg : ∀ v, f v ≤ g v) (hg : PotLe G d g K) : PotLe G d f K := fun x =>
  (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hfg y) (Walks.greenFn_nonneg G d x y)).trans (hg x)

/-- Nonnegative scaling of `PotLe`. -/
private lemma potLe_smul {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {f : V → ℝ} {c K : ℝ}
    (hc : 0 ≤ c) (hf : PotLe G d f K) : PotLe G d (fun v => c * f v) (c * K) := fun x => by
  have e : ∑ y, Walks.greenFn G d x y * (c * f y) = c * ∑ y, Walks.greenFn G d x y * f y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (hf x) hc

/-- `armR C₁ S = C₁ (⌊log₂ S⌋ + 1) ≤ C₁ S` for `S ≥ 2`. -/
private lemma armR_le_mul (C₁ : ℕ) {S : ℕ} (hS : 2 ≤ S) : armR C₁ S ≤ C₁ * S := by
  unfold armR
  have h1 : 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 (by omega)
  have h2 : Nat.log 2 S < 2 ^ Nat.log 2 S := Nat.lt_two_pow_self
  exact Nat.mul_le_mul_left C₁ (by omega)

/-- Uniform polynomial bound in `S ≥ 2` for the three terms of `armCost`. -/
private lemma armCost_poly_bound (C₁ D D' : ℕ) {Crf Crc : ℝ} (hCrf : 0 ≤ Crf) (hCrc : 0 ≤ Crc)
    {S : ℕ} (hS : 2 ≤ S) :
    (S : ℝ) ^ D' * (Crf * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1)) +
    (S : ℝ) ^ D' * (Crc * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2) +
    Crf * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1) ≤
      ((6 + 2 * ((C₁ : ℝ) + 2)) * Crf + 9 * Crc) * (S : ℝ) ^ (D' + 2 * D + 2) := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := by linarith
  have hSD1 : (1 : ℝ) ≤ (S : ℝ) ^ D := one_le_pow₀ hS1
  have h1 : (S : ℝ) ^ D' * (Crf * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1)) ≤
      6 * Crf * (S : ℝ) ^ (D' + 2 * D + 2) := by
    have ha : (S : ℝ) + 1 ≤ 2 * (S : ℝ) := by linarith
    have hb : ((2 * S ^ D : ℕ) : ℝ) + 1 ≤ 3 * (S : ℝ) ^ D := by push_cast; linarith
    have hpow : (S : ℝ) ^ (D' + D + 1) ≤ (S : ℝ) ^ (D' + 2 * D + 2) :=
      pow_le_pow_right₀ hS1 (by omega)
    calc (S : ℝ) ^ D' * (Crf * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1))
        ≤ (S : ℝ) ^ D' * (Crf * (2 * (S : ℝ)) * (3 * (S : ℝ) ^ D)) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hS0 _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left ha hCrf) hb (by positivity) (by positivity)
      _ = 6 * Crf * (S : ℝ) ^ (D' + D + 1) := by
          rw [pow_add, pow_add, pow_one]; ring
      _ ≤ 6 * Crf * (S : ℝ) ^ (D' + 2 * D + 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have h2 : (S : ℝ) ^ D' * (Crc * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2) ≤
      9 * Crc * (S : ℝ) ^ (D' + 2 * D + 2) := by
    have hs1 : (S : ℝ) ≤ (S : ℝ) ^ (D + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hS1 (by omega : 1 ≤ D + 1)
    have hs2 : ((S ^ D : ℕ) : ℝ) ≤ (S : ℝ) ^ (D + 1) := by
      push_cast; exact pow_le_pow_right₀ hS1 (by omega)
    have hs3 : (2 : ℝ) ≤ (S : ℝ) ^ (D + 1) := hS2.trans hs1
    have hsum : (S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2 ≤ 3 * (S : ℝ) ^ (D + 1) := by linarith
    have hsq : ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2 ≤ (3 * (S : ℝ) ^ (D + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    calc (S : ℝ) ^ D' * (Crc * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2)
        ≤ (S : ℝ) ^ D' * (Crc * (3 * (S : ℝ) ^ (D + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hCrc) (pow_nonneg hS0 _)
      _ = 9 * Crc * (S : ℝ) ^ (D' + 2 * D + 2) := by
          have hexp : D' + 2 * D + 2 = D' + (D + 1) * 2 := by omega
          rw [hexp, pow_add (S : ℝ) D', pow_mul (S : ℝ) (D + 1) 2, mul_pow]; ring
  have h3 : Crf * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1) ≤
      2 * ((C₁ : ℝ) + 2) * Crf * (S : ℝ) ^ (D' + 2 * D + 2) := by
    have ha : (S : ℝ) + 1 ≤ 2 * (S : ℝ) := by linarith
    have hR : (armR C₁ S : ℝ) ≤ (C₁ : ℝ) * (S : ℝ) := by exact_mod_cast armR_le_mul C₁ hS
    have hb : ((S + armR C₁ S : ℕ) : ℝ) + 1 ≤ ((C₁ : ℝ) + 2) * (S : ℝ) := by
      push_cast; linarith
    have hpow : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ (D' + 2 * D + 2) :=
      pow_le_pow_right₀ hS1 (by omega)
    calc Crf * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1)
        ≤ Crf * (2 * (S : ℝ)) * (((C₁ : ℝ) + 2) * (S : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha hCrf) hb (by positivity) (by positivity)
      _ = 2 * ((C₁ : ℝ) + 2) * Crf * (S : ℝ) ^ 2 := by ring
      _ ≤ 2 * ((C₁ : ℝ) + 2) * Crf * (S : ℝ) ^ (D' + 2 * D + 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

end helpers

/-- **[ARM-COST]** (`SCClkSibMajNodes.lean:91`): `armCost` has potential norm (single pivot) and
cost norm (changing exterior) `≤ C S^{D₄}` (`paper/parts/pathpairs.tex:47-55`). -/
theorem arm_cost_proof {d : ℕ} (hd : 2 ≤ d) (H_rfp : RootFailPotStmt d)
    (H_rcp : RootContactPotStmt d) : ArmCostStmt d := by
  obtain ⟨Crfp, hCrfp0, hrfp⟩ := H_rfp
  obtain ⟨Crcp, hCrcp0, hrcp⟩ := H_rcp
  obtain ⟨Crfcur, hCrfcur0, hrfcur⟩ := SCClkRows.N.rootFailCur_unifRem hd
  obtain ⟨Crccur, hCrccur0, hrccur⟩ := SCClkRows.N.rootContactCur_unifRem hd
  set Crf : ℝ := max Crfp Crfcur
  set Crc : ℝ := max Crcp Crccur
  have hCrf0 : 0 ≤ Crf := le_trans hCrfp0 (le_max_left _ _)
  have hCrc0 : 0 ≤ Crc := le_trans hCrcp0 (le_max_left _ _)
  intro C₁ D D'
  refine ⟨D' + 2 * D + 2, (6 + 2 * ((C₁ : ℝ) + 2)) * Crf + 9 * Crc, by positivity, ?_⟩
  intro S hS
  have hSD'0 : (0 : ℝ) ≤ (S : ℝ) ^ D' := by positivity
  have hpoly := armCost_poly_bound C₁ D D' hCrf0 hCrc0 hS
  constructor
  · -- Single pivot: potential norm `PotLe`
    intro V _ _ G _ hdeg
    have hpt : ∀ v : V,
        ∑ i ∈ univ.filter (G.Adj v), armCost G (univ.erase v) d C₁ D D' i S ≤
          (S : ℝ) ^ D' * (∑ i ∈ univ.filter (G.Adj v),
            ∑ x, SCGreen.greenLe G d S i x * bFail G d (2 * S ^ D) x) +
          (S : ℝ) ^ D' * (∑ i ∈ univ.filter (G.Adj v),
            ∑ x, SCGreen.greenLe (restr G (univ.erase v)) d S i x *
              ∑ y ∈ (univ.filter (G.Adj v)).erase i,
                SCGreen.greenLe (restr G (univ.erase v)) d (S ^ D) x y) +
          (∑ i ∈ univ.filter (G.Adj v),
            ∑ x, SCGreen.greenLe G d S i x * bFail G d (S + armR C₁ S) x) := by
      intro v
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := armCost_le G (by omega) hdeg (univ.erase v) C₁ D D' i hS
      rwa [rootsOf_erase_eq G v] at h
    have hp1 := potLe_smul hSD'0 (hrfp V G hdeg S (2 * S ^ D))
    have hp2 := potLe_smul hSD'0 (hrcp V G hdeg S (S ^ D))
    have hp3 := hrfp V G hdeg S (S + armR C₁ S)
    have hsum := sib_potLe_add (sib_potLe_add hp1 hp2) hp3
    refine fun x => (potLe_of_le hpt hsum x).trans ?_
    have hm1 : (S : ℝ) ^ D' * (Crfp * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1)) ≤
        (S : ℝ) ^ D' * (Crf * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hSD'0
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    have hm2 : (S : ℝ) ^ D' * (Crcp * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2) ≤
        (S : ℝ) ^ D' * (Crc * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hSD'0
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hm3 : Crfp * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1) ≤
        Crf * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    linarith
  · -- Changing exterior: cost norm `UnifRem`
    intro V _ _ P
    have hlive : ∀ t, 0 ≤ t → ∀ (w : Word d t), P.bareLiveP t w →
        armCostCur P C₁ D D' S t w ≤
          (S : ℝ) ^ D' * rootFailCur P S (2 * S ^ D) t w +
          (S : ℝ) ^ D' * rootContactCur P S (S ^ D) t w +
          rootFailCur P S (S + armR C₁ S) t w := by
      intro t _ w hw
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
      unfold armCostCur rootFailCur rootContactCur
      rw [hbs]
      dsimp only
      rw [extV_filter_adj_eq_curRoots P w hbs]
      set l := SCGreen.barePath P w
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := armCost_le P.GS (by omega) P.GS_degree_le (extV P l) C₁ D D' i hS
      rw [rootsOf_extV_eq_exX P l] at h1
      have hleG : restr P.GS (extV P l) ≤ SCForest.exH P l := restr_extV_le_exH P l
      have hcontact : ∑ x, SCGreen.greenLe (restr P.GS (extV P l)) d S i x *
            ∑ y ∈ (SCForest.exX P l).erase i,
              SCGreen.greenLe (restr P.GS (extV P l)) d (S ^ D) x y ≤
          ∑ x, SCGreen.greenLe (SCForest.exH P l) d S i x *
            ∑ y ∈ (SCForest.exX P l).erase i,
              SCGreen.greenLe (SCForest.exH P l) d (S ^ D) x y := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul
          (SCGreen.greenLe_mono_graph hleG S i x)
          (Finset.sum_le_sum fun y _ => SCGreen.greenLe_mono_graph hleG (S ^ D) x y)
          (Finset.sum_nonneg fun y _ => SCGreen.greenLe_nonneg _ _ _ _ _)
          (SCGreen.greenLe_nonneg _ _ _ _ _)
      have hmul := mul_le_mul_of_nonneg_left hcontact hSD'0
      linarith
    have hu1 := rootcost_fixed_unifRem_smul P.bareLiveP hSD'0 (hrfcur V P S (2 * S ^ D))
    have hu2 := rootcost_fixed_unifRem_smul P.bareLiveP hSD'0 (hrccur V P S (S ^ D))
    have hu3 := hrfcur V P S (S + armR C₁ S)
    have husum := sib_unifRem_add (sib_unifRem_add hu1 hu2) hu3
    have hbound : (S : ℝ) ^ D' * (Crfcur * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1)) +
        (S : ℝ) ^ D' * (Crccur * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2) +
        Crfcur * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1) ≤
        ((6 + 2 * ((C₁ : ℝ) + 2)) * Crf + 9 * Crc) * (S : ℝ) ^ (D' + 2 * D + 2) := by
      have hm1 : (S : ℝ) ^ D' * (Crfcur * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1)) ≤
          (S : ℝ) ^ D' * (Crf * ((S : ℝ) + 1) * (((2 * S ^ D : ℕ) : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hSD'0
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
      have hm2 : (S : ℝ) ^ D' * (Crccur * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2) ≤
          (S : ℝ) ^ D' * (Crc * ((S : ℝ) + ((S ^ D : ℕ) : ℝ) + 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hSD'0
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hm3 : Crfcur * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1) ≤
          Crf * ((S : ℝ) + 1) * (((S + armR C₁ S : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
      linarith
    intro k t w
    exact (s1_remSum_mono P.bareLiveP 0 hlive k t w (Nat.zero_le t)).trans
      ((husum k t w).trans hbound)

end N
end SM
end SCClkSib
end CritFPTAS
