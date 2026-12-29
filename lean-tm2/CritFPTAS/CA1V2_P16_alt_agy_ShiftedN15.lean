import CritFPTAS.CA1V2_P16_alt_agy_ShiftedN15Base
import CritFPTAS.SCLevelsN1518Close
import CritFPTAS.ConcreteEU4Final

/-!
# CA-1 v2, P16 (`altAgy`). Unconditional Shifted Per-Level `(N15)` Theorem

Proves the shifted per-level `(N15)` estimate (`levels.md:227–240`; `stops.md:42, 79`) for the
concrete `D6.auxiliary` rows and shifted retained test `D8.retained` / `D8.first`, at explicit
`d`-only constants `(C_sh, Cg_sh, κ_sh)` (zero dependence on Revision 1 `D0.rawRows`), importing
the §1–§4 base infrastructure from `CA1V2_P16_alt_agy_ShiftedN15Base.lean`:

- `δcapSh`, `δeffSh`, `M0Sh`, `epsSh`, `c14Sh`, `r14Sh`, `C14Sh`, `κ_sh`, `κ_sh_pos`,
  `Cg_word`, `Cg_sh` (`≤ D0.listRate d`), `C_word`, `C_sh`.
- `shifted_n15_word_muC`, `shifted_n15_all_muC`, and `shifted_n15_jointLaw2`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.ShiftedN15

open Finset Real AH ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open CritFPTAS.CA1V2J
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option linter.defProp false
set_option linter.style.haveILetI false

/-! ## 5. Unconditional shifted `(N15)` constants and per-level theorems -/

section ShiftedN15Main

variable {d : ℕ} (hd : 2 ≤ d)

private lemma mR_eq_of_compOf_sh {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {H : SimpleGraph Λ} {mR : Λ → ℕ} (hmR : ∀ α β, H.Adj α β → mR α = mR β)
    {S : Finset Λ} {α β : Λ} (hα : α ∈ S) (hβ : β ∈ compOf H S α) : mR β = mR α := by
  obtain ⟨_, ⟨p⟩⟩ := (mem_compOf_iff hα).1 hβ
  suffices h : ∀ {u v : (S : Set Λ)}, (H.induce (S : Set Λ)).Walk u v → mR v.1 = mR u.1 from h p
  intro u v q
  induction q with
  | nil => rfl
  | @cons x y z hxy _ ih => exact ih.trans (hmR x.1 y.1 hxy).symm

private def walk_map_subset_sh {Λ : Type} {H : SimpleGraph Λ} {S₁ S₂ : Finset Λ}
    (hsub : S₁ ⊆ S₂) : ∀ {u v : (S₁ : Set Λ)},
    (H.induce (S₁ : Set Λ)).Walk u v → (H.induce (S₂ : Set Λ)).Walk ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩
  | _, _, .nil => .nil
  | u, _, .cons (v := w) h q =>
    SimpleGraph.Walk.cons (G := H.induce (S₂ : Set Λ))
      (u := (⟨u.1, hsub u.2⟩ : (S₂ : Set Λ))) (v := (⟨w.1, hsub w.2⟩ : (S₂ : Set Λ)))
      h (walk_map_subset_sh hsub q)

private lemma compOf_subset_of_subset_sh {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {H : SimpleGraph Λ} {S₁ S₂ : Finset Λ} (hsub : S₁ ⊆ S₂) {α : Λ} (hα : α ∈ S₁) :
    compOf H S₁ α ⊆ compOf H S₂ α := by
  intro β hβ
  have hβS : β ∈ S₁ := compOf_subset H S₁ α hβ
  obtain ⟨_, ⟨p⟩⟩ := (mem_compOf_iff hα).1 hβ
  exact (mem_compOf_iff (hsub hα)).2 ⟨hsub hβS, ⟨walk_map_subset_sh hsub p⟩⟩

private lemma exists_recItem_of_retained_sh {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : LabGeom) (N1 r : ℕ) (δ : ℝ)
    (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    (Ls : ∀ l, LabLevel V d (Λ l))
    (Q : ∀ l, Λ l → Prop)
    {l : ℕ} (hN1 : N1 ≤ l) (hlr : l ≤ r) (α : Λ l) (σ : V → Bool)
    (hret : isRetained ((Ls l).prox G P.K0 l) ((Ls l).mR P.c0 l)
      (Real.exp (-δ * l)) ((Ls l).S G) α σ)
    (hQ : Q l α) :
    ∃ S ∈ recSet G P N1 r δ Λ Ls σ, ∃ β ∈ S.1.2, Q S.1.1.val β := by
  let H := (Ls l).prox G P.K0 l
  let mR := (Ls l).mR P.c0 l
  let mSet := markedSet (Real.exp (-δ * l)) ((Ls l).S G) σ
  let C := compOf H mSet α
  have hαm : α ∈ mSet := mem_filter.mpr ⟨mem_univ _, hret.1⟩
  have hmRall : ∀ β ∈ C, mR β ≤ C.card := fun β hβ => by
    dsimp only [mR]
    rw [mR_eq_of_compOf_sh (fun _ _ h => (Ls l).mR_eq_of_prox G P.K0 l P.c0 h) hαm hβ]
    exact hret.2
  let S : RecItem G d P N1 r Λ Ls := ⟨⟨⟨l, Nat.lt_succ_of_le hlr⟩, C⟩, hN1, isConn_compOf hαm, hmRall⟩
  exact ⟨S, mem_filter.mpr ⟨mem_univ _, α, mem_compOf_self hαm, rfl⟩, α, mem_compOf_self hαm, hQ⟩

/-- Explicit `d`-only upper cap on `D0.markLoss hd` needed for `kappa0 > 0` in shifted `(N15)`
(matches `SCLevelsN1518N_n15_high_bridge.δcapK` at `ct = 1/4, Cm = CmT, Cp = initialCap`). -/
def δcapSh (_hd : 2 ≤ d) : ℝ :=
  let ct : ℝ := 1 / 4
  let m0 := min (c1N9 d ct 0) (c2N9 d ct ConcreteCA1.L.CmT 1 0)
  min (m0 / (2 * ((b2N13 d : ℝ) + 1)))
    (min (6 * (m0 - 2 * (b5N5 d / (D0.initialCap : ℝ))))
      (6 * (c1N9 d ct 0 - b5N5 d / (ConcreteCA1.L.CmT : ℝ))))

lemma δcapSh_pos : 0 < δcapSh hd := by
  have hCmCp : CmCpOK d (P15.Certs.certRows hd D0.initialCap) :=
    cmCpOK_of_nat hd (by change 13 ≤ 97; decide) (by change 24 * 97 + 1 ≤ D0.initialCap; decide)
  obtain ⟨_, _, hA2, hE⟩ := hCmCp
  have hct : ctRC (P15.Certs.certRows hd D0.initialCap) = 1 / 4 := by
    unfold ctRC P15.Certs.certRows D0.rawRows; dsimp only; norm_num
  rw [hct] at hA2 hE
  dsimp only [P15.Certs.certRows, D0.rawRows] at hA2 hE
  have hb5 : 0 ≤ b5N5 d / (D0.initialCap : ℝ) := by unfold b5N5; positivity
  unfold δcapSh
  refine lt_min (div_pos (by linarith) (by positivity)) (lt_min (by linarith) (by linarith))

/-- Effective threshold for `(N14)` monotonicity (`≤ D0.markLoss hd` and `≤ lv_n14.choose`). -/
def δeffSh : ℝ :=
  min (D0.markLoss hd)
    (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
      (D0.geometry_ok hd) (D0.geometry_tree hd)).choose

lemma δeffSh_pos : 0 < δeffSh hd :=
  lt_min (D0.markLoss_pos hd)
    (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
      (D0.geometry_ok hd) (D0.geometry_tree hd)).choose_spec.1

lemma δeffSh_le_markLoss : δeffSh hd ≤ D0.markLoss hd := min_le_left _ _

lemma δeffSh_le_n14 :
    δeffSh hd ≤ (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
      (D0.geometry_ok hd) (D0.geometry_tree hd)).choose := min_le_right _ _

/-- Auxiliary `M0` for shifted `(N15)`. -/
def M0Sh : ℕ :=
  ⌈3 * Real.log d / (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd)⌉₊ + 1

lemma one_le_M0Sh : 1 ≤ M0Sh hd := Nat.le_add_left 1 _

lemma M0Sh_gt : 3 * Real.log d / (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd) < (M0Sh hd : ℝ) := by
  unfold M0Sh; push_cast
  linarith [Nat.le_ceil (3 * Real.log d / (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd))]

/-- Auxiliary `(N9w)` slack `ε` for shifted `(N15)`. -/
def epsSh : ℝ := epsN9 d (1 / 4) ConcreteCA1.L.CmT (1 / (M0Sh hd : ℝ))

lemma epsSh_pos : 0 < epsSh hd := by
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hM0 : (0 : ℝ) < (M0Sh hd : ℝ) := Nat.cast_pos.mpr (one_le_M0Sh hd)
  have hCm : (0 : ℝ) < (ConcreteCA1.L.CmT : ℝ) := by norm_num [ConcreteCA1.L.CmT]
  unfold epsSh epsN9
  exact lt_min (by positivity) (by positivity)

private def lv15Inst :=
  lvn15_nonroot hd 4 (P15.Certs.markC hd) 4 3 (D0.copies d) le_rfl (by decide)
    ConcreteCA1.L.CmT (M0Sh hd) (by change 1 ≤ 97; decide) (one_le_M0Sh hd) (epsSh hd) (epsSh_pos hd)
    (by
      have h4 : (1 / 2 - 1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
      rw [h4]; exact le_rfl)

private def C5Sh : ℝ := (lv15Inst hd).choose
private def C1Sh : ℝ := (lv15Inst hd).choose_spec.choose
private def C2Sh : ℝ := (lv15Inst hd).choose_spec.choose_spec.choose
private def C3Sh : ℝ := (lv15Inst hd).choose_spec.choose_spec.choose_spec.choose

private lemma lv15Inst_nonneg :
    0 ≤ C5Sh hd ∧ 0 ≤ C1Sh hd ∧ 0 ≤ C2Sh hd ∧ 0 ≤ C3Sh hd := by
  obtain ⟨h1, h2, h3, h4, _⟩ := (lv15Inst hd).choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨h1, h2, h3, h4⟩

private def n14Step1 :=
  (lv_n14 hd (openNodes_proof hd) (D0.geometry hd) (D0.walkLen hd)
    (D0.geometry_ok hd) (D0.geometry_tree hd)).choose_spec.2
    (δeffSh hd) (δeffSh_pos hd) (δeffSh_le_n14 hd)

/-- `(N14)` decay rate at `δeffSh hd`. -/
def c14Sh : ℝ := (n14Step1 hd).choose

lemma c14Sh_pos : 0 < c14Sh hd := (n14Step1 hd).choose_spec.1

private def n14Inst :=
  (n14Step1 hd).choose_spec.2
    (3 * (D0.copies d : ℝ) * C5Sh hd)
    (b5N5 d / ((M0Sh hd : ℝ) * (ConcreteCA1.L.CmT : ℝ)))
    (D0.copies d)
    (by have := (lv15Inst_nonneg hd).1; positivity)
    (by unfold b5N5; positivity)
    (by unfold D0.copies D0.roles; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- `(N14)` threshold depth `r₁₄` for shifted `(N15)`. -/
def r14Sh : ℕ := (n14Inst hd).choose

/-- `(N14)` prefactor `C₁₄` for shifted `(N15)`. -/
def C14Sh : ℝ := (n14Inst hd).choose_spec.choose

lemma r14Sh_pos : 1 ≤ r14Sh hd := (n14Inst hd).choose_spec.choose_spec.1
lemma C14Sh_nonneg : 0 ≤ C14Sh hd := (n14Inst hd).choose_spec.choose_spec.2.1

/-- **Shifted `(N15)` exponential decay rate `κ_sh hd`** (depends only on `d`). -/
def κ_sh : ℝ :=
  Probe3LEVELS.kappa0
    (c1N9 d (1 / 4) (epsSh hd))
    (c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 (epsSh hd))
    (c2N9 d (1 / 4) ConcreteCA1.L.CmT (1 / (M0Sh hd : ℝ)) (epsSh hd))
    ((b2N13 d : ℝ) * D0.markLoss hd)
    (b5N5 d)
    (δeffSh hd)
    (c14Sh hd)
    ConcreteCA1.L.CmT D0.initialCap (M0Sh hd)

/-- Positivity of `κ_sh hd` whenever `D0.markLoss hd ≤ δcapSh hd`. -/
theorem κ_sh_pos (hδ : D0.markLoss hd ≤ δcapSh hd) : 0 < κ_sh hd := by
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hCm : (1 : ℝ) ≤ (ConcreteCA1.L.CmT : ℝ) := by norm_num [ConcreteCA1.L.CmT]
  have hM0_1 : (1 : ℝ) ≤ (M0Sh hd : ℝ) := by exact_mod_cast (one_le_M0Sh hd)
  have hδ0 : 0 < D0.markLoss hd := D0.markLoss_pos hd
  have hδe : 0 < δeffSh hd := δeffSh_pos hd
  have hδe_le : δeffSh hd ≤ D0.markLoss hd := δeffSh_le_markLoss hd
  have hε2 : epsSh hd ≤ (1 / (M0Sh hd : ℝ)) * Real.log d / (24 * (ConcreteCA1.L.CmT : ℝ)) := min_le_right _ _
  have hL3 : 3 * Real.log d < (M0Sh hd : ℝ) * (2 * (ConcreteCA1.L.CmT : ℝ) * δeffSh hd) := by
    have hgt := M0Sh_gt hd
    rwa [div_lt_iff₀ (by positivity)] at hgt
  have hεδ : 36 * epsSh hd ≤ δeffSh hd := by
    have h1 : epsSh hd * (24 * (ConcreteCA1.L.CmT : ℝ) * (M0Sh hd : ℝ)) ≤ Real.log d := by
      have : (1 / (M0Sh hd : ℝ)) * Real.log d / (24 * (ConcreteCA1.L.CmT : ℝ)) =
          Real.log d / (24 * (ConcreteCA1.L.CmT : ℝ) * (M0Sh hd : ℝ)) := by field_simp
      rw [this] at hε2
      rwa [le_div_iff₀ (by positivity)] at hε2
    have hpos : 0 < 24 * (ConcreteCA1.L.CmT : ℝ) * (M0Sh hd : ℝ) := by positivity
    by_contra hcon; push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hpos
    nlinarith
  set m0 := min (c1N9 d (1 / 4) 0) (c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 0)
  have hδ1 : D0.markLoss hd ≤ m0 / (2 * ((b2N13 d : ℝ) + 1)) :=
    hδ.trans (min_le_left _ _)
  have hδ2 : D0.markLoss hd ≤ 6 * (m0 - 2 * (b5N5 d / (D0.initialCap : ℝ))) :=
    hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : D0.markLoss hd ≤ 6 * (c1N9 d (1 / 4) 0 - b5N5 d / (ConcreteCA1.L.CmT : ℝ)) :=
    hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1' : D0.markLoss hd * (2 * ((b2N13 d : ℝ) + 1)) ≤ m0 :=
    (le_div_iff₀ (by positivity)).mp hδ1
  have hc1e : c1N9 d (1 / 4) (epsSh hd) = c1N9 d (1 / 4) 0 - 3 * epsSh hd := by unfold c1N9; ring
  have hc2e : c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 (epsSh hd) = c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 0 - 3 * epsSh hd := by
    unfold c2N9; ring
  have hmine : min (c1N9 d (1 / 4) (epsSh hd)) (c2N9 d (1 / 4) ConcreteCA1.L.CmT 1 (epsSh hd)) =
      m0 - 3 * epsSh hd := by
    rw [hc1e, hc2e, min_sub_sub_right]
  have hc3 : (1 / (M0Sh hd : ℝ)) * Real.log d / (8 * (ConcreteCA1.L.CmT : ℝ)) ≤
      c2N9 d (1 / 4) ConcreteCA1.L.CmT (1 / (M0Sh hd : ℝ)) (epsSh hd) :=
    c2N9_apriori hd (by change 1 ≤ 97; decide) (by rw [div_le_one (by linarith)]; exact hM0_1)
      le_rfl hε2
  unfold κ_sh
  apply Probe3LEVELS.kappa0_pos
  · rw [hmine]; linarith
  · rw [hmine]; nlinarith [Nat.cast_nonneg (α := ℝ) (b2N13 d)]
  · rw [hc1e]; linarith
  · exact lt_of_lt_of_le (by positivity) hc3
  · rw [show b5N5 d = 3 * Real.log d from rfl,
      div_lt_iff₀ (by positivity : (0 : ℝ) < (M0Sh hd : ℝ) * (ConcreteCA1.L.CmT : ℝ))]
    nlinarith
  · exact c14Sh_pos hd

/-- Shifted `(N15)` growth rate in `reach` (for a single word `y₀`). -/
def Cg_word (_hd : 2 ≤ d) : ℝ := 2 * Real.log d + Real.log ((d : ℝ) + 1) + Real.log ((d : ℝ) + 2) + 1

/-- **Shifted `(N15)` total growth rate `Cg_sh hd`** (summed over all `y₀ ∈ wordsLe d reach`);
satisfies `Cg_sh hd ≤ D0.listRate d`. -/
def Cg_sh (_hd : 2 ≤ d) : ℝ := 2 * Real.log d + 2 * Real.log ((d : ℝ) + 1) + Real.log ((d : ℝ) + 2) + 1

lemma Cg_word_nonneg : 0 ≤ Cg_word hd := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have h1' : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  unfold Cg_word; positivity

lemma Cg_sh_nonneg : 0 ≤ Cg_sh hd := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have h1' : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  unfold Cg_sh; positivity

lemma Cg_sh_le_listRate : Cg_sh hd ≤ D0.listRate d := by
  have h1 : Real.log ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ d + 2 by omega))
  have hb : (0 : ℝ) ≤ (b2N13 d : ℝ) := Nat.cast_nonneg _
  unfold Cg_sh D0.listRate
  nlinarith

private lemma exp_card_listSet (_hd : 2 ≤ d) (reach : ℕ) :
    ((P19S.listSet d reach).card : ℝ) ≤
      9 * ((d : ℝ) + 2) ^ 2 * Real.exp ((Real.log ((d : ℝ) + 2) + 1) * reach) := by
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h1 : ((P19S.listSet d reach).card : ℝ) ≤
      3 * (((reach : ℝ) + 3) * ((d : ℝ) + 2) ^ (reach + 2)) := by
    exact_mod_cast P19S.listSet_card (d := d) reach
  have h2 : (reach : ℝ) + 3 ≤ 3 * Real.exp reach := by
    linarith [Real.add_one_le_exp (reach : ℝ)]
  have h3 : ((d : ℝ) + 2) ^ (reach + 2) =
      ((d : ℝ) + 2) ^ 2 * Real.exp (Real.log ((d : ℝ) + 2) * reach) := by
    rw [pow_add, mul_comm, P19S.pow_exp _ hd2 reach]
  calc ((P19S.listSet d reach).card : ℝ)
      ≤ 3 * (((reach : ℝ) + 3) * ((d : ℝ) + 2) ^ (reach + 2)) := h1
    _ ≤ 3 * ((3 * Real.exp reach) *
          (((d : ℝ) + 2) ^ 2 * Real.exp (Real.log ((d : ℝ) + 2) * reach))) := by
        rw [h3]; gcongr
    _ = 9 * ((d : ℝ) + 2) ^ 2 * (Real.exp (Real.log ((d : ℝ) + 2) * reach) * Real.exp reach) := by
        ring
    _ = 9 * ((d : ℝ) + 2) ^ 2 * Real.exp ((Real.log ((d : ℝ) + 2) + 1) * reach) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma exp_card_wordsLe (hd : 2 ≤ d) (reach : ℕ) :
    ((wordsLe d reach).card : ℝ) ≤ 2 * Real.exp (Real.log ((d : ℝ) + 1) * reach) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1 : ((wordsLe d reach).card : ℝ) ≤ 2 * ((d : ℝ) + 1) ^ reach := by
    exact_mod_cast card_wordsLe_le (by omega : 1 ≤ d) reach
  rw [P19S.pow_exp _ hd1 reach] at h1
  exact h1

private def C5LowSh : ℝ :=
  (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)).choose * (d : ℝ) *
    ((Nat.factorial 6 : ℕ) : ℝ) * Real.exp (Real.log d) / (Real.log d) ^ 6

private lemma C5LowSh_nonneg : 0 ≤ C5LowSh hd := by
  have hC := (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)).choose_spec.1
  have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  unfold C5LowSh; positivity

private def CidxSh (_hd : 2 ≤ d) : ℝ := 27 * ((d : ℝ) + 2) ^ 2
private def C13BaseSh : ℝ := CidxSh hd * D0.recordConst hd
private def C14BaseSh : ℝ := 9 * ((d : ℝ) + 2) ^ 2 * C14Sh hd

/-- Single-word prefactor for shifted `(N15)`. -/
def C_word : ℝ :=
  let m0 : ℝ := D0.copies d
  let highC := Probe3LEVELS.Cn15 m0 (C5Sh hd) (C1Sh hd)
    (C2Sh hd * (d : ℝ) ^ 8) (C3Sh hd * (d : ℝ) ^ 8) m0 (C13BaseSh hd) (C14BaseSh hd)
  let lowN5 := m0 * C5LowSh hd *
    (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
      3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd))
  let lowRec := 9 * m0 * C13BaseSh hd *
    Real.exp (((b2N13 d : ℝ) * D0.markLoss hd + max (κ_sh hd) 0) * r14Sh hd)
  max highC (lowN5 + lowRec)

/-- **All-words prefactor `C_sh hd` for shifted `(N15)`** (depends only on `d`). -/
def C_sh : ℝ := 2 * C_word hd

lemma C_word_nonneg : 0 ≤ C_word hd := by
  have hm0 : (0 : ℝ) ≤ (D0.copies d : ℝ) := Nat.cast_nonneg _
  have hC5l := C5LowSh_nonneg hd
  have hC13 : 0 ≤ C13BaseSh hd := mul_nonneg (by unfold CidxSh; positivity) (D0.recordConst_nonneg hd)
  refine le_trans ?_ (le_max_right _ _)
  positivity

lemma C_sh_nonneg : 0 ≤ C_sh hd := mul_nonneg (by norm_num) (C_word_nonneg hd)

/-- **Shifted `(N15)` for one prescribed word `y₀` on `muC x.P.GS d`**, for all
`4 * (1 + reach) + D0.firstTest hd ≤ start ≤ r` and `y₀.length ≤ reach`. -/
theorem shifted_n15_word_muC (hδ : D0.markLoss hd ≤ δcapSh hd)
    (x : Instc d) (w : Word d x.t) (L : Plan d) (s : D6.Status x)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hCp : D0.initialCap ≤ L.Cp) (hCm : L.Cm = ConcreteCA1.L.CmT)
    (n o reach start r : ℕ) (y₀ : Wd d)
    (hstart : 4 * (1 + reach) + D0.firstTest hd ≤ start)
    (hsr : start ≤ r) (hy₀ : y₀.length ≤ reach)
    (ν : (x.V → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, SCCutsPre.muC x.P.GS d σ = 0 → ν σ = 0) :
    let rp := D6.auxiliary x w L s
    let J := winLongRows rp n o
    let Fy : LvRows x.V d (D6.Index d x.t) := { rp.F with y := fun _ => y₀ }
    ∑ σ, ν σ * ∑ i ∈ J.filter (fun i => y₀ ∈ (rp.F.T i).S),
        (rowA x.P.GS (bbOf x.P w) L.Cm Fy r (firstAux hd x w L s start reach) i σ ^ 2 +
          |rowE x.P.GS (bbOf x.P w) x.t L.Cm L.Cp Fy r i σ|) ≤
      C_word hd * Real.exp (Cg_word hd * reach) * Real.exp (-(κ_sh hd * r)) *
        (zN5 x.P.GS d (bbList (bbOf x.P w) x.t) + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
  dsimp only
  let rp := D6.auxiliary x w L s
  let J := winLongRows rp n o
  let Jy := J.filter (fun i => y₀ ∈ (rp.F.T i).S)
  let bb := bbOf x.P w
  let Z₀ := zN5 x.P.GS d (bbList bb x.t)
  let P₀ := D0.geometry hd
  let N1 := D0.firstTest hd
  let ell := firstAux hd x w L s start reach
  have hκpos : 0 < κ_sh hd := κ_sh_pos hd hδ
  have hZ1 : 1 ≤ Z₀ := zN5_ge_one x.P.GS hd x.P.GS_degree_le _
  have hZ0 : 0 ≤ Z₀ := by linarith only [hZ1]
  have hK0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC x.P.GS d) :=
    SCProb.kl_nonneg_of_le ν _ hν (muC_nonneg x.P.GS hd) hac (by rw [muC_sum x.P.GS hd, hν1])
  have hZK0 : 0 ≤ Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d) := by linarith only [hZ0, hK0]
  have hN1r : N1 ≤ r := by omega
  have hrep := P15.certified_rows hd x ht w hw L s D0.initialCap
  -- Reduce `L.Cp` to `D0.initialCap` by `SCLevels.lv_mono`, and rewrite `L.Cm = ConcreteCA1.L.CmT`
  have hmono : ∑ σ, ν σ * ∑ i ∈ Jy,
        (rowA x.P.GS bb L.Cm { rp.F with y := fun _ => y₀ } r ell i σ ^ 2 +
          |rowE x.P.GS bb x.t L.Cm L.Cp { rp.F with y := fun _ => y₀ } r i σ|) ≤
      ∑ σ, ν σ * ∑ i ∈ Jy,
        (rowA x.P.GS bb ConcreteCA1.L.CmT { rp.F with y := fun _ => y₀ } r ell i σ ^ 2 +
          |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap { rp.F with y := fun _ => y₀ } r i σ|) := by
    rw [hCm]
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => SCLevels.lv_mono d x.V x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap L.Cp hCp
        { rp.F with y := fun _ => y₀ } r ell i σ) (hν σ)
  refine hmono.trans ?_
  -- Build the restricted `LvRows` on `ι := { i // i ∈ Jy }`
  let ι := { i : D6.Index d x.t // i ∈ Jy }
  let FJ : LvRows x.V d ι :=
    { pos := fun i => rp.F.pos i.1
      T := fun i => rp.F.T i.1
      y := fun _ => y₀
      W := fun i => rp.F.W i.1
      pm := fun i => rp.F.pm i.1 }
  have hFJ_OK : ∀ i : ι, RowOK x.P.GS d bb x.t 4 (P15.Certs.markC hd) 3 reach FJ i := by
    intro i
    have hiL : i.1 ∈ rowsL rp := (mem_filter.mp (mem_filter.mp i.2).1).1
    have hr0 := hrep.1 i.1 hiL
    exact ⟨hr0.pos_le, hr0.adj, hr0.fwd, hr0.wlo, hr0.whi, hr0.adm, (mem_filter.mp i.2).2,
      hy₀.trans (Nat.le_add_right _ 3)⟩
  have hFJ_mult : ∀ p : ℕ, ((univ : Finset ι).filter (fun i => FJ.pos i = p)).card ≤ D0.copies d := by
    intro p
    have hcard_r : (((univ : Finset ι).filter (fun i => FJ.pos i = p)).card : ℝ) ≤ (D0.copies d : ℝ) := by
      have h1 : (((univ : Finset ι).filter (fun i => FJ.pos i = p)).card : ℝ) =
          ∑ i ∈ Jy, Probe3LEVELS.ind (rp.F.pos i = p) := by
        rw [← Finset.sum_boole, Finset.sum_coe_sort Jy (fun i => if rp.F.pos i = p then (1 : ℝ) else 0)]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : rp.F.pos i = p <;> simp [Probe3LEVELS.ind, h]
      have hsub : Jy ⊆ (rowsL rp).filter (fun i => i.len = n ∧ i.off = o) := fun i hi => by
        obtain ⟨hJ, _⟩ := mem_filter.mp hi
        obtain ⟨hiL, hlen, hoff, _⟩ := mem_filter.mp hJ
        exact mem_filter.mpr ⟨hiL, hlen, hoff⟩
      exact h1.le.trans ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Probe3LEVELS.ind_nonneg _).trans
        (P15.multiplicity x w s L n o p))
    exact_mod_cast hcard_r
  -- Combined finite index set of record systems: regular (`listSet d reach`) ⊕ short (`wordsLe × listSet`)
  let Idx := ↥(P19S.listSet d reach) ⊕ ↥(wordsLe d reach ×ˢ P19S.listSet d reach)
  let ΛIdx : Idx → ℕ → Type := fun u l => match u with
    | .inl ℓ => ↥(P19S.region hd x w N1 reach ℓ.1 l)
    | .inr yℓ => ShortActive hd x w L s n o reach yℓ.1.1 yℓ.1.2 l
  letI : ∀ u l, Fintype (ΛIdx u l) := fun u l => match u with
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  letI : ∀ u l, DecidableEq (ΛIdx u l) := fun u l => match u with
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  let LsIdx : ∀ u : Idx, ∀ l : ℕ, LabLevel x.V d (ΛIdx u l) := fun u l => match u with
    | .inl ℓ => P19S.sys hd x w s N1 reach ℓ.1 l
    | .inr yℓ => shortSys hd x w L s n o reach yℓ.1.1 yℓ.1.2 l
  have hIdx_ok : ∀ u : Idx, ∀ l : ℕ, N1 ≤ l → LabLevelOK x.P.GS d P₀ (D0.walkLen hd) l Z₀ (LsIdx u l) := by
    rintro (ℓ | yℓ) l _
    · exact P19S.sys_ok hd x w s le_rfl reach ℓ.1 l
    · exact shortSys_ok hd x w L s ht hw n o reach yℓ.1.1 yℓ.1.2 l
  -- Combined record type, value, selector, and size
  let ρ := ∀ u : Idx, Finset (RecItem x.P.GS d P₀ N1 r (ΛIdx u) (LsIdx u))
  let RecU : ∀ u : Idx, (x.V → Bool) → Finset (RecItem x.P.GS d P₀ N1 r (ΛIdx u) (LsIdx u)) :=
    fun u σ => recSet x.P.GS P₀ N1 r (D0.markLoss hd) (ΛIdx u) (LsIdx u) σ
  let Rec : (x.V → Bool) → ρ := fun σ u => RecU u σ
  let sz : ρ → ℝ := fun q => ∑ u : Idx, recSz (q u)
  let selU : ∀ u : Idx, Finset (RecItem x.P.GS d P₀ N1 r (ΛIdx u) (LsIdx u)) → ι → Prop :=
    fun u qu i => match u with
    | .inl ℓ => ∃ S ∈ qu, ∃ α ∈ S.1.2, α.1.1.1 = P15.Labels.site hd x w i.1
    | .inr yℓ => ∃ S ∈ qu, ∃ α ∈ S.1.2, α.1.1.1.1 = i.1
  let sel : ρ → ι → Prop := fun q i => ∃ u : Idx, selU u (q u) i
  -- Check `hsel`: `r < FJ.R i ∧ ell i σ ≤ r → sel (Rec σ) i`
  have hsel_all : ∀ σ (i : ι), r < FJ.R i → ell i.1 σ ≤ r → sel (Rec σ) i := by
    intro σ i hR hell
    obtain ⟨l, hlIco, hret⟩ := (firstIn_le_iff _ hR).mp hell
    have hst_l : start ≤ l := (mem_Ico.mp hlIco).1
    have hlr : l ≤ r := Nat.le_of_lt_succ (mem_Ico.mp hlIco).2
    have h4l : 4 * (1 + reach) + N1 ≤ l := hstart.trans hst_l
    have hN1l : N1 ≤ l := by omega
    have hiL : i.1 ∈ rowsL rp := (mem_filter.mp (mem_filter.mp i.2).1).1
    obtain ⟨ha, ha_pos, _, _, _, _, _⟩ := P15.Labels.facts hd x w L s ht hw i.1 hiL
    unfold retainedAux at hret
    rw [ha] at hret
    dsimp only at hret
    by_cases hsm : P15.Labels.small hd x w l i.1
    · have hsm' : D6.slab x (D6.site x w (P15.Labels.key hd x w i.1)) < (D0.geometry hd).Cstar * l := hsm
      rw [if_pos hsm'] at hret
      obtain ⟨y₁, hy₁_desc, k, hmk⟩ := hret
      have hy₁_S : y₁ ∈ (rp.F.T i.1).S := by
        rcases mem_insert.mp (mem_filter.mp hy₁_desc).1 with rfl | hmem
        · exact (hrep.1 i.1 hiL).adm.cut.root_mem
        · exact hmem
      have hy₁_len : y₁.length ≤ reach := (mem_filter.mp hy₁_desc).2
      let ℓ := shortListNo x w L s i.1 y₁ k
      have hmemIdx : (y₁, ℓ) ∈ wordsLe d reach ×ˢ P19S.listSet d reach :=
        mem_product.mpr ⟨(mem_wordsLe_iff d reach y₁).mpr hy₁_len, shortListNo_mem x w L s i.1 hy₁_len k⟩
      let u : Idx := .inr ⟨(y₁, ℓ), hmemIdx⟩
      let α : ShortActive hd x w L s n o reach y₁ ℓ l :=
        ⟨⟨(⟨i.1, (mem_filter.mp i.2).1⟩, k), lt_of_le_of_lt hlr hR⟩, h4l, hsm, hy₁_S, hy₁_len, rfl⟩
      have hret_s : isRetained ((LsIdx u l).prox x.P.GS P₀.K0 l) ((LsIdx u l).mR P₀.c0 l)
          (Real.exp (-(D0.markLoss hd) * l)) ((LsIdx u l).S x.P.GS) α σ := by
        refine (shortSys_retained_iff hd x w L s ht hw n o reach y₁ ℓ l _ α σ).mpr ?_
        have hveq : D6.vertex x w = bb := D6.vertex_eq x w hw
        simpa only [hveq] using hmk
      exact ⟨u, exists_recItem_of_retained_sh x.P.GS P₀ N1 r (D0.markLoss hd)
        (ΛIdx u) (LsIdx u) (fun _ α' => α'.1.1.1.1 = i.1) hN1l hlr α σ hret_s rfl⟩
    · have hsm' : ¬ D6.slab x (D6.site x w (P15.Labels.key hd x w i.1)) < (D0.geometry hd).Cstar * l := hsm
      rw [if_neg hsm'] at hret
      obtain ⟨y₁, k, hm, hret_r⟩ := hret
      have ha_le : (P15.Labels.key hd x w i.1).1 ≤ x.t := by
        rw [ha_pos]; exact (hrep.1 i.1 hiL).pos_le
      obtain ⟨hα, hret_sys⟩ := P19S.reg_retained hd x w hw s N1 reach l h4l
        (P15.Labels.key hd x w i.1) ha_le y₁ k hm (ConcreteD4.restrictS4 x.P.S σ) hret_r
      have hret_σ := (P19S.sys_retained_on_S hd x w s N1 reach _ l _ ⟨_, hα⟩ σ).mpr hret_sys
      let ℓ := D8.listNo x (P15.Labels.site hd x w i.1, y₁, k)
      let u : Idx := .inl ⟨ℓ, P19S.listNo_mem x hm⟩
      let α : ΛIdx u l := ⟨⟨(P15.Labels.site hd x w i.1, y₁, k), hm⟩, hα⟩
      exact ⟨u, exists_recItem_of_retained_sh x.P.GS P₀ N1 r (D0.markLoss hd)
        (ΛIdx u) (LsIdx u) (fun _ α' => α'.1.1.1 = P15.Labels.site hd x w i.1) hN1l hlr α σ hret_σ rfl⟩
  -- Check `hsz`: `∑ i : ι, ind (sel q i) ≤ D0.copies d * sz q`
  have hsz_all : ∀ q : ρ, ∑ i : ι, Probe3LEVELS.ind (sel q i) ≤ (D0.copies d : ℝ) * sz q := by
    intro q
    have hpt : ∀ i : ι, Probe3LEVELS.ind (sel q i) ≤ ∑ u : Idx, Probe3LEVELS.ind (selU u (q u) i) := by
      intro i
      by_cases hs : sel q i
      · obtain ⟨u, hu⟩ := hs
        rw [Probe3LEVELS.ind_true ⟨u, hu⟩, ← Probe3LEVELS.ind_true hu]
        exact single_le_sum (f := fun u' => Probe3LEVELS.ind (selU u' (q u') i))
          (fun _ _ => Probe3LEVELS.ind_nonneg _) (mem_univ u)
      · rw [Probe3LEVELS.ind_false hs]; exact sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _
    calc ∑ i : ι, Probe3LEVELS.ind (sel q i)
        ≤ ∑ i : ι, ∑ u : Idx, Probe3LEVELS.ind (selU u (q u) i) := sum_le_sum fun i _ => hpt i
      _ = ∑ u : Idx, ∑ i : ι, Probe3LEVELS.ind (selU u (q u) i) := sum_comm
      _ ≤ ∑ u : Idx, (D0.copies d : ℝ) * recSz (q u) := by
          refine sum_le_sum fun u _ => ?_
          cases u with
          | inl ℓ =>
            have hSpt : ∀ i : ι, Probe3LEVELS.ind (selU (.inl ℓ) (q (.inl ℓ)) i) ≤
                ∑ S ∈ q (.inl ℓ), ∑ α ∈ S.1.2,
                  Probe3LEVELS.ind (α.1.1.1 = P15.Labels.site hd x w i.1) := by
              intro i
              by_cases hs : selU (.inl ℓ) (q (.inl ℓ)) i
              · obtain ⟨S, hSq, α, hαS, hEq⟩ := hs
                rw [Probe3LEVELS.ind_true ⟨S, hSq, α, hαS, hEq⟩, ← Probe3LEVELS.ind_true hEq]
                exact (single_le_sum (f := fun α' : ΛIdx (.inl ℓ) S.1.1.val =>
                    Probe3LEVELS.ind (α'.1.1.1 = P15.Labels.site hd x w i.1))
                    (fun _ _ => Probe3LEVELS.ind_nonneg _) hαS).trans
                  (single_le_sum (f := fun S' => ∑ α' ∈ S'.1.2,
                    Probe3LEVELS.ind (α'.1.1.1 = P15.Labels.site hd x w i.1))
                    (fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _) hSq)
              · rw [Probe3LEVELS.ind_false hs]
                exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _
            calc ∑ i : ι, Probe3LEVELS.ind (selU (.inl ℓ) (q (.inl ℓ)) i)
                ≤ ∑ i : ι, ∑ S ∈ q (.inl ℓ), ∑ α ∈ S.1.2,
                    Probe3LEVELS.ind (α.1.1.1 = P15.Labels.site hd x w i.1) := sum_le_sum fun i _ => hSpt i
              _ = ∑ S ∈ q (.inl ℓ), ∑ α ∈ S.1.2, ∑ i : ι,
                    Probe3LEVELS.ind (α.1.1.1 = P15.Labels.site hd x w i.1) := by
                  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
              _ ≤ ∑ S ∈ q (.inl ℓ), ∑ _α ∈ S.1.2, (D0.copies d : ℝ) := by
                  refine sum_le_sum fun S _ => sum_le_sum fun α _ => ?_
                  have hcard : (((univ : Finset ι).filter fun i =>
                      α.1.1.1 = P15.Labels.site hd x w i.1).card : ℝ) ≤ (D0.copies d : ℝ) := by
                    rcases ((univ : Finset ι).filter fun i =>
                        α.1.1.1 = P15.Labels.site hd x w i.1).eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
                    · rw [he, card_empty, Nat.cast_zero]; exact Nat.cast_nonneg _
                    · have hpos_i0 : ∀ i : ι, α.1.1.1 = P15.Labels.site hd x w i.1 →
                          FJ.pos i = FJ.pos i₀ := by
                        intro i hi
                        have hsite : P15.Labels.site hd x w i.1 = P15.Labels.site hd x w i₀.1 :=
                          hi.symm.trans (mem_filter.mp hi₀).2
                        have hb1 := (P15.Labels.facts hd x w L s ht hw i.1
                          (mem_filter.mp (mem_filter.mp i.2).1).1).2.2.1
                        have hb0 := (P15.Labels.facts hd x w L s ht hw i₀.1
                          (mem_filter.mp (mem_filter.mp i₀.2).1).1).2.2.1
                        have hv_eq : bb (FJ.pos i) = bb (FJ.pos i₀) :=
                          hb1.symm.trans ((congrArg Prod.fst hsite).trans hb0)
                        exact (bbOf_isBackbone x.P w hw).2 _ _ (hFJ_OK i).pos_le (hFJ_OK i₀).pos_le hv_eq
                      have hsub : (univ : Finset ι).filter (fun i => α.1.1.1 = P15.Labels.site hd x w i.1) ⊆
                          (univ : Finset ι).filter (fun i => FJ.pos i = FJ.pos i₀) :=
                        fun i hi => mem_filter.mpr ⟨mem_univ _, hpos_i0 i (mem_filter.mp hi).2⟩
                      exact_mod_cast (card_le_card hsub).trans (hFJ_mult (FJ.pos i₀))
                  have hsum_eq : ∑ i : ι, Probe3LEVELS.ind (α.1.1.1 = P15.Labels.site hd x w i.1) =
                      (((univ : Finset ι).filter fun i => α.1.1.1 = P15.Labels.site hd x w i.1).card : ℝ) := by
                    rw [← Finset.sum_boole]
                    refine sum_congr rfl fun i _ => ?_
                    by_cases h : α.1.1.1 = P15.Labels.site hd x w i.1 <;> simp [Probe3LEVELS.ind, h]
                  rw [hsum_eq]; exact hcard
              _ = (D0.copies d : ℝ) * recSz (q (.inl ℓ)) := by
                  unfold recSz recItemSz
                  simp_rw [sum_const, nsmul_eq_mul, mul_comm _ (D0.copies d : ℝ)]
                  rw [mul_sum]
          | inr yℓ =>
            have hSpt : ∀ i : ι, Probe3LEVELS.ind (selU (.inr yℓ) (q (.inr yℓ)) i) ≤
                ∑ S ∈ q (.inr yℓ), ∑ α ∈ S.1.2,
                  Probe3LEVELS.ind (α.1.1.1.1 = i.1) := by
              intro i
              by_cases hs : selU (.inr yℓ) (q (.inr yℓ)) i
              · obtain ⟨S, hSq, α, hαS, hEq⟩ := hs
                rw [Probe3LEVELS.ind_true ⟨S, hSq, α, hαS, hEq⟩, ← Probe3LEVELS.ind_true hEq]
                exact (single_le_sum (f := fun α' : ΛIdx (.inr yℓ) S.1.1.val =>
                    Probe3LEVELS.ind (α'.1.1.1.1 = i.1))
                    (fun _ _ => Probe3LEVELS.ind_nonneg _) hαS).trans
                  (single_le_sum (f := fun S' => ∑ α' ∈ S'.1.2,
                    Probe3LEVELS.ind (α'.1.1.1.1 = i.1))
                    (fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _) hSq)
              · rw [Probe3LEVELS.ind_false hs]
                exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _
            calc ∑ i : ι, Probe3LEVELS.ind (selU (.inr yℓ) (q (.inr yℓ)) i)
                ≤ ∑ i : ι, ∑ S ∈ q (.inr yℓ), ∑ α ∈ S.1.2,
                    Probe3LEVELS.ind (α.1.1.1.1 = i.1) := sum_le_sum fun i _ => hSpt i
              _ = ∑ S ∈ q (.inr yℓ), ∑ α ∈ S.1.2, ∑ i : ι,
                    Probe3LEVELS.ind (α.1.1.1.1 = i.1) := by
                  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
              _ ≤ ∑ S ∈ q (.inr yℓ), ∑ _α ∈ S.1.2, (D0.copies d : ℝ) := by
                  refine sum_le_sum fun S _ => sum_le_sum fun α _ => ?_
                  have hcard : ((univ : Finset ι).filter fun i => α.1.1.1.1 = i.1).card ≤ 1 := by
                    refine card_le_one.mpr fun i₁ h₁ i₂ h₂ => Subtype.ext ?_
                    exact ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
                  have hsum_eq : ∑ i : ι, Probe3LEVELS.ind (α.1.1.1.1 = i.1) =
                      (((univ : Finset ι).filter fun i => α.1.1.1.1 = i.1).card : ℝ) := by
                    rw [← Finset.sum_boole]
                    refine sum_congr rfl fun i _ => ?_
                    by_cases h : α.1.1.1.1 = i.1 <;> simp [Probe3LEVELS.ind, h]
                  rw [hsum_eq]
                  have h1 : 1 ≤ D0.copies d := by
                    unfold D0.copies; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
                  exact_mod_cast hcard.trans h1
              _ = (D0.copies d : ℝ) * recSz (q (.inr yℓ)) := by
                  unfold recSz recItemSz
                  simp_rw [sum_const, nsmul_eq_mul, mul_comm _ (D0.copies d : ℝ)]
                  rw [mul_sum]
      _ = (D0.copies d : ℝ) * sz q := by rw [← mul_sum]
  -- Card bound on `Idx`: `|Idx| ≤ CidxSh * exp ((log (d+2) + log (d+1) + 1) * reach)`
  have hIdx_card : (Fintype.card Idx : ℝ) ≤
      CidxSh hd * Real.exp ((Real.log ((d : ℝ) + 2) + Real.log ((d : ℝ) + 1) + 1) * reach) := by
    have hcard_nat : Fintype.card Idx =
        (P19S.listSet d reach).card + (wordsLe d reach).card * (P19S.listSet d reach).card := by
      simp [Idx, Fintype.card_sum, Fintype.card_coe, card_product]
    rw [hcard_nat]; push_cast
    have hL1 := exp_card_listSet hd reach
    have hW1 := exp_card_wordsLe hd reach
    have h1le : (1 : ℝ) ≤ Real.exp (Real.log ((d : ℝ) + 1) * reach) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d + 1 by omega)))
        (Nat.cast_nonneg _))
    calc ((P19S.listSet d reach).card : ℝ) +
          ((wordsLe d reach).card : ℝ) * ((P19S.listSet d reach).card : ℝ)
        = (1 + ((wordsLe d reach).card : ℝ)) * ((P19S.listSet d reach).card : ℝ) := by ring
      _ ≤ (3 * Real.exp (Real.log ((d : ℝ) + 1) * reach)) *
          (9 * ((d : ℝ) + 2) ^ 2 * Real.exp ((Real.log ((d : ℝ) + 2) + 1) * reach)) := by
          gcongr; linarith only [h1le, hW1]
      _ = CidxSh hd * (Real.exp ((Real.log ((d : ℝ) + 2) + 1) * reach) *
          Real.exp (Real.log ((d : ℝ) + 1) * reach)) := by unfold CidxSh; ring
      _ = CidxSh hd * Real.exp ((Real.log ((d : ℝ) + 2) + Real.log ((d : ℝ) + 1) + 1) * reach) := by
          rw [← Real.exp_add]; congr 2; ring
  -- Check `hN13` for the combined record `(Rec, sz)`
  let C13_eff : ℝ := C13BaseSh hd * Real.exp ((Real.log ((d : ℝ) + 2) + Real.log ((d : ℝ) + 1) + 1) * reach)
  have hC13_eff_nn : 0 ≤ C13_eff :=
    mul_nonneg (mul_nonneg (by unfold CidxSh; positivity) (D0.recordConst_nonneg hd)) (Real.exp_pos _).le
  have hN13_ok : ∑ σ, ν σ * sz (Rec σ) + SCProb.entR ν Rec ≤
      C13_eff * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
    have hsum_sz : ∑ σ, ν σ * sz (Rec σ) = ∑ u : Idx, ∑ σ, ν σ * recSz (RecU u σ) := by
      simp_rw [sz, mul_sum]; exact sum_comm
    have hent := entR_pi_le ν hν hν1 RecU
    have hperU : ∀ u : Idx,
        ∑ σ, ν σ * recSz (RecU u σ) + SCProb.entR ν (RecU u) ≤
          D0.recordConst hd * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := fun u =>
      P19S.recBound hd x.V x.P.GS x.P.GS_degree_le Z₀ hZ1 (ΛIdx u) (LsIdx u) (hIdx_ok u)
        r hN1r ν hν hν1 hac
    calc ∑ σ, ν σ * sz (Rec σ) + SCProb.entR ν Rec
        ≤ ∑ u : Idx, (∑ σ, ν σ * recSz (RecU u σ) + SCProb.entR ν (RecU u)) := by
          rw [hsum_sz, sum_add_distrib]; exact add_le_add le_rfl hent
      _ ≤ ∑ _u : Idx, D0.recordConst hd * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := sum_le_sum fun u _ => hperU u
      _ = (Fintype.card Idx : ℝ) * (D0.recordConst hd * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (CidxSh hd * Real.exp ((Real.log ((d : ℝ) + 2) + Real.log ((d : ℝ) + 1) + 1) * reach)) *
            (D0.recordConst hd * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
              (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) :=
          mul_le_mul_of_nonneg_right hIdx_card
            (mul_nonneg (mul_nonneg (D0.recordConst_nonneg hd) (Real.exp_pos _).le) hZK0)
      _ = C13_eff * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by unfold C13_eff C13BaseSh; ring
  -- Split into `r14Sh hd ≤ r` (main `lvn15_nonroot` + `lv_n14`) vs `r < r14Sh hd` (`n15_low` + `hN13_ok`)
  have hlhs_eq : ∑ σ, ν σ * ∑ i ∈ Jy,
        (rowA x.P.GS bb ConcreteCA1.L.CmT { rp.F with y := fun _ => y₀ } r ell i σ ^ 2 +
          |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap { rp.F with y := fun _ => y₀ } r i σ|) =
      ∑ σ, ν σ * ∑ i : ι,
        (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ ^ 2 +
          |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap FJ r i σ|) := by
    refine sum_congr rfl fun σ _ => congrArg (ν σ * ·) ?_
    rw [← Finset.sum_coe_sort Jy]; rfl
  rw [hlhs_eq]
  by_cases hr14 : r14Sh hd ≤ r
  · -- High regime `r ≥ r14Sh`: apply `lvn15_nonroot` + `lv_n14` at `δeffSh hd`
    let U : (ι × Fin 3) → (x.V → Bool) → Prop := fun z σ =>
      ∃ (hR : r < rp.F.R z.1.1) (hreg : ¬ P15.Labels.small hd x w r z.1.1)
        (hm : (P15.Labels.site hd x w z.1.1, y₀, z.2) ∈ D8.potential x P₀ reach r)
        (hα : (⟨(P15.Labels.site hd x w z.1.1, y₀, z.2), hm⟩ : ↥(D8.potential x P₀ reach r)) ∈
          P19S.region hd x w N1 reach (D8.listNo x (P15.Labels.site hd x w z.1.1, y₀, z.2)) r),
        let M := P19S.sys hd x w s N1 reach (D8.listNo x (P15.Labels.site hd x w z.1.1, y₀, z.2)) r
        isUnretained (M.prox x.P.GS P₀.K0 r) (M.mR P₀.c0 r)
          (Real.exp (-(δeffSh hd) * r)) (M.S x.P.GS) ⟨_, hα⟩ σ
    have hA3pt : ∀ (z : ι × Fin 3) (σ : x.V → Bool),
        r < FJ.R z.1 → 4 * (1 + reach) + N1 ≤ r → r < ell z.1.1 σ →
        |rowS x.P.GS bb FJ r z σ| ≤ Real.exp (-(δeffSh hd) * r) ∨ U z σ := by
      intro z σ hR h4r hlt
      have hnot := not_test_of_lt_firstIn hsr hR hlt
      have hiL : z.1.1 ∈ rowsL rp := (mem_filter.mp (mem_filter.mp z.1.2).1).1
      have hsh_f : rp.short z.1.1 = false := (mem_filter.mp (mem_filter.mp z.1.2).1).2.2.2
      obtain ⟨ha, ha_pos, _, _, _, _, _⟩ := P15.Labels.facts hd x w L s ht hw z.1.1 hiL
      have hδle : Real.exp (-(D0.markLoss hd) * r) ≤ Real.exp (-(δeffSh hd) * r) :=
        Real.exp_le_exp.mpr (by nlinarith only [δeffSh_le_markLoss hd, Nat.cast_nonneg (α := ℝ) r])
      by_cases hmk : Real.exp (-(δeffSh hd) * r) < |rowS x.P.GS bb FJ r z σ|
      · by_cases hsm : P15.Labels.small hd x w r z.1.1
        · exfalso
          apply hnot
          have hsm' : D6.slab x (D6.site x w (P15.Labels.key hd x w z.1.1)) < (D0.geometry hd).Cstar * r := hsm
          unfold retainedAux; rw [ha]; dsimp only; rw [if_pos hsm']
          have hveq : D6.vertex x w = bb := D6.vertex_eq x w hw
          have hy₀_S : y₀ ∈ (rp.F.T z.1.1).S := (mem_filter.mp z.1.2).2
          have hrow_on_S : rowS x.P.GS bb FJ r z σ =
              rowS x.P.GS (D6.vertex x w) { rp.F with y := fun _ => y₀ } r (z.1.1, z.2)
                (ConcreteD4.restrictS4 x.P.S σ) := by
            have htp := shifted_short_pair hd x w L s ht hw reach r h4r z.1.1 hiL hR y₀ hy₀_S hy₀ z.2
            rw [hveq]
            have hlhs : rowS x.P.GS bb FJ r z σ =
                rowS x.P.GS bb { rp.F with y := fun _ => y₀ } r (z.1.1, z.2) σ := rfl
            rw [hlhs, rowS_eq, rowS_eq]
            congr 1
            unfold nestS
            rw [P19S.cut_on_S x htp.1 htp.2.1 σ, P19S.cut_on_S x htp.1 (Or.inl htp.2.2.1) σ]
          refine ⟨y₀, mem_filter.mpr ⟨mem_insert_of_mem hy₀_S, hy₀⟩, z.2, ?_⟩
          rw [← hrow_on_S]; exact lt_of_le_of_lt hδle hmk
        · right
          have hy₀_S : y₀ ∈ (rp.F.T z.1.1).S := (mem_filter.mp z.1.2).2
          obtain ⟨hm, hSeq⟩ := shifted_rowS_eq_reg hd x w L s ht hw reach r h4r z.1.1 hiL hsh_f
            hR hsm y₀ hy₀_S hy₀ z.2
          have ha_le : (P15.Labels.key hd x w z.1.1).1 ≤ x.t := by
            rw [ha_pos]; exact (hrep.1 z.1.1 hiL).pos_le
          have hα : (⟨(P15.Labels.site hd x w z.1.1, y₀, z.2), hm⟩ : ↥(D8.potential x P₀ reach r)) ∈
              P19S.region hd x w N1 reach (D8.listNo x (P15.Labels.site hd x w z.1.1, y₀, z.2)) r := by
            obtain ⟨-, hadj, -, -, -, -, _⟩ := P19S.pot_facts hd x hm
            have hadj' : x.P.GS.Adj (bb (P15.Labels.key hd x w z.1.1).1)
                (D6.center x (P15.Labels.site hd x w z.1.1)) := by
              have : (P15.Labels.site hd x w z.1.1).1 = bb (P15.Labels.key hd x w z.1.1).1 := by
                change D6.vertex x w _ = _; rw [D6.vertex_eq x w hw]
              rw [← this]; exact hadj
            have hd0 := (P19S.pctr_dist hd x hm).trans (by exact_mod_cast hy₀ :
              ((y₀.length : ℕ) : ℕ∞) ≤ (reach : ℕ∞))
            refine mem_filter.mpr ⟨mem_univ _, h4r, rfl, ?_⟩
            refine ⟨(P15.Labels.key hd x w z.1.1).1, ha_le,
              D6.center x (P15.Labels.site hd x w z.1.1), hadj', rfl, ?_⟩
            exact hd0.trans (by exact_mod_cast (Nat.le_add_left reach _))
          let ℓ := D8.listNo x (P15.Labels.site hd x w z.1.1, y₀, z.2)
          let M := P19S.sys hd x w s N1 reach ℓ r
          have hSM_eq : M.S x.P.GS ⟨_, hα⟩ σ = rowS x.P.GS bb FJ r z σ := (hSeq σ).symm
          have hmkM : isMark (Real.exp (-(δeffSh hd) * r)) (M.S x.P.GS) ⟨_, hα⟩ σ := by
            unfold isMark; rw [hSM_eq]; exact hmk
          refine ⟨hR, hsm, hm, hα, hmkM, ?_⟩
          -- Monotonicity: unretained at `δeffSh ≤ D0.markLoss` because not retained at `D0.markLoss`
          by_contra hge
          have hret_eff : isRetained (M.prox x.P.GS P₀.K0 r) (M.mR P₀.c0 r)
              (Real.exp (-(δeffSh hd) * r)) (M.S x.P.GS) ⟨_, hα⟩ σ :=
            ⟨hmkM, Nat.le_of_not_lt hge⟩
          have hsub_mk : markedSet (Real.exp (-(δeffSh hd) * r)) (M.S x.P.GS) σ ⊆
              markedSet (Real.exp (-(D0.markLoss hd) * r)) (M.S x.P.GS) σ := fun β hβ =>
            mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hδle (mem_filter.mp hβ).2⟩
          have hret_ml : isRetained (M.prox x.P.GS P₀.K0 r) (M.mR P₀.c0 r)
              (Real.exp (-(D0.markLoss hd) * r)) (M.S x.P.GS) ⟨_, hα⟩ σ :=
            ⟨lt_of_le_of_lt hδle hret_eff.1,
              hret_eff.2.trans (card_le_card (compOf_subset_of_subset_sh hsub_mk
                (mem_filter.mpr ⟨mem_univ _, hret_eff.1⟩)))⟩
          have hret_S := (P19S.sys_retained_on_S hd x w s N1 reach ℓ r _ ⟨_, hα⟩ σ).mp hret_ml
          -- Lift retention from restricted `P19S.sys` back to `D8.shiftedLabels`
          have hret_full : isRetained ((D8.shiftedLabels x s P₀ reach r).prox x.P.GS P₀.K0 r)
              ((D8.shiftedLabels x s P₀ reach r).mR P₀.c0 r)
              (Real.exp (-(D0.markLoss hd) * r)) ((D8.shiftedLabels x s P₀ reach r).S x.P.GS)
              ⟨(P15.Labels.site hd x w z.1.1, y₀, z.2), hm⟩ (ConcreteD4.restrictS4 x.P.S σ) := by
            refine ⟨hret_S.1, ?_⟩
            -- The induced component in `region` embeds into the full component in `potential`
            let Hfull := (D8.shiftedLabels x s P₀ reach r).prox x.P.GS P₀.K0 r
            let mFull := markedSet (Real.exp (-(D0.markLoss hd) * r))
              ((D8.shiftedLabels x s P₀ reach r).S x.P.GS) (ConcreteD4.restrictS4 x.P.S σ)
            let Csub := compOf (M.prox x.P.GS P₀.K0 r)
              (markedSet (Real.exp (-(D0.markLoss hd) * r)) (M.S x.P.GS) (ConcreteD4.restrictS4 x.P.S σ))
              ⟨_, hα⟩
            have hαm_sub : (⟨_, hα⟩ : ΛIdx (.inl ⟨ℓ, P19S.listNo_mem x hm⟩) r) ∈
                markedSet (Real.exp (-(D0.markLoss hd) * r)) (M.S x.P.GS)
                  (ConcreteD4.restrictS4 x.P.S σ) :=
              mem_filter.mpr ⟨mem_univ _, hret_S.1⟩
            have hαm_full : (⟨(P15.Labels.site hd x w z.1.1, y₀, z.2), hm⟩ :
                ↥(D8.potential x P₀ reach r)) ∈ mFull :=
              mem_filter.mpr ⟨mem_univ _, hret_S.1⟩
            have hmap : ∀ β ∈ Csub, β.1 ∈ compOf Hfull mFull ⟨_, hm⟩ := by
              intro β hβ
              obtain ⟨hβm, ⟨walk⟩⟩ := (mem_compOf_iff hαm_sub).mp hβ
              have hβ_full : β.1 ∈ mFull := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hβm).2⟩
              refine (mem_compOf_iff hαm_full).mpr ⟨hβ_full, ⟨?_⟩⟩
              have hlift : ∀ {u v : (markedSet (Real.exp (-(D0.markLoss hd) * r)) (M.S x.P.GS) (ConcreteD4.restrictS4 x.P.S σ) : Set ↥(P19S.region hd x w N1 reach ℓ r))},
                  ((M.prox x.P.GS P₀.K0 r).induce (markedSet (Real.exp (-(D0.markLoss hd) * r)) (M.S x.P.GS) (ConcreteD4.restrictS4 x.P.S σ) : Set ↥(P19S.region hd x w N1 reach ℓ r))).Walk u v →
                  (Hfull.induce (mFull : Set ↥(D8.potential x P₀ reach r))).Walk
                    ⟨u.1.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp u.2).2⟩⟩
                    ⟨v.1.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp v.2).2⟩⟩ := by
                intro u v wlk
                induction wlk with
                | nil => exact SimpleGraph.Walk.nil
                | @cons u1 u2 u3 hadj _ ih =>
                  refine SimpleGraph.Walk.cons ?_ ih
                  have hne : u1.1.1 ≠ u2.1.1 := fun h => hadj.1 (Subtype.ext h)
                  have hlst : (D8.shiftedLabels x s P₀ reach r).lst u1.1.1 =
                      (D8.shiftedLabels x s P₀ reach r).lst u2.1.1 :=
                    (P19S.region_facts hd x w u1.1).2.1.trans (P19S.region_facts hd x w u2.1).2.1.symm
                  exact ⟨hne, hlst, hadj.2.2⟩
              exact hlift walk
            have hle_card : Csub.card ≤ (compOf Hfull mFull ⟨_, hm⟩).card :=
              card_le_card_of_injOn Subtype.val hmap fun _ _ _ _ h => Subtype.ext h
            exact hret_S.2.trans hle_card
          apply hnot
          have hsm' : ¬ D6.slab x (D6.site x w (P15.Labels.key hd x w z.1.1)) < (D0.geometry hd).Cstar * r := hsm
          unfold retainedAux; rw [ha]; dsimp only; rw [if_neg hsm']
          exact ⟨y₀, z.2, hm, hret_full⟩
      · left; exact le_of_not_gt hmk
    -- Check `hN14` by splitting `I` over `ℓ ∈ P19S.listSet d reach`
    let C14_eff : ℝ := C14BaseSh hd * Real.exp ((Real.log ((d : ℝ) + 2) + 1) * reach)
    have hN14_ok : ∀ I : Finset (ι × Fin 3),
        (I.card : ℝ) ≤ (3 * (D0.copies d : ℝ) * C5Sh hd) *
            Real.exp ((b5N5 d / ((M0Sh hd : ℝ) * (ConcreteCA1.L.CmT : ℝ))) * r) * Z₀ →
        ∑ σ, ν σ * ∑ z ∈ I, Probe3LEVELS.ind (U z σ) ≤
          C14_eff * Real.exp (-(c14Sh hd) * r) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
      intro I hI
      let Iℓ (ℓ : ℕ) : Finset (ι × Fin 3) :=
        I.filter fun z =>
          (∃ (hR : r < rp.F.R z.1.1) (hreg : ¬ P15.Labels.small hd x w r z.1.1)
            (hm : (P15.Labels.site hd x w z.1.1, y₀, z.2) ∈ D8.potential x P₀ reach r),
            (⟨(P15.Labels.site hd x w z.1.1, y₀, z.2), hm⟩ : ↥(D8.potential x P₀ reach r)) ∈
              P19S.region hd x w N1 reach ℓ r) ∧
          D8.listNo x (P15.Labels.site hd x w z.1.1, y₀, z.2) = ℓ
      have hdisj : Set.PairwiseDisjoint (P19S.listSet d reach : Set ℕ) Iℓ := by
        intro ℓ₁ _ ℓ₂ _ hne
        refine disjoint_left.mpr fun z h1 h2 => hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hsplit : ∀ σ, ∑ z ∈ I, Probe3LEVELS.ind (U z σ) ≤
          ∑ ℓ ∈ P19S.listSet d reach, ∑ z ∈ Iℓ ℓ, Probe3LEVELS.ind (U z σ) := by
        intro σ
        rw [← sum_biUnion hdisj]
        have hsub : I.filter (fun z => U z σ) ⊆ (P19S.listSet d reach).biUnion Iℓ := by
          intro z hz
          obtain ⟨hzI, hR, hreg, hm, hα, _⟩ := mem_filter.mp hz
          exact mem_biUnion.mpr ⟨_, P19S.listNo_mem x hm,
            mem_filter.mpr ⟨hzI, ⟨hR, hreg, hm, hα⟩, rfl⟩⟩
        calc ∑ z ∈ I, Probe3LEVELS.ind (U z σ)
            = ∑ z ∈ I.filter (fun z => U z σ), Probe3LEVELS.ind (U z σ) := by
                rw [sum_filter]; refine sum_congr rfl fun z _ => ?_
                by_cases hu : U z σ <;> simp [Probe3LEVELS.ind, hu]
          _ ≤ ∑ z ∈ (P19S.listSet d reach).biUnion Iℓ, Probe3LEVELS.ind (U z σ) :=
                sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Probe3LEVELS.ind_nonneg _
      have hperL : ∀ ℓ ∈ P19S.listSet d reach,
          ∑ σ, ν σ * ∑ z ∈ Iℓ ℓ, Probe3LEVELS.ind (U z σ) ≤
            C14Sh hd * Real.exp (-(c14Sh hd) * r) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
        intro ℓ hℓ
        let χℓ := { z : ι × Fin 3 //
          (∃ (hR : r < rp.F.R z.1.1) (hreg : ¬ P15.Labels.small hd x w r z.1.1)
            (hm : (P15.Labels.site hd x w z.1.1, y₀, z.2) ∈ D8.potential x P₀ reach r),
            (⟨(P15.Labels.site hd x w z.1.1, y₀, z.2), hm⟩ : ↥(D8.potential x P₀ reach r)) ∈
              P19S.region hd x w N1 reach ℓ r) ∧
          D8.listNo x (P15.Labels.site hd x w z.1.1, y₀, z.2) = ℓ }
        let labℓ : χℓ → ↥(P19S.region hd x w N1 reach ℓ r) := fun z =>
          ⟨⟨(P15.Labels.site hd x w z.1.1.1, y₀, z.1.2), z.2.1.choose_spec.choose_spec.choose⟩,
            z.2.1.choose_spec.choose_spec.choose_spec⟩
        have hmultℓ : ∀ α : ↥(P19S.region hd x w N1 reach ℓ r),
            ((univ : Finset χℓ).filter (fun z => labℓ z = α)).card ≤ D0.copies d := by
          intro α
          let S := (univ : Finset χℓ).filter (fun z => labℓ z = α)
          change S.card ≤ D0.copies d
          rcases S.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
          · rw [he, card_empty]; exact Nat.zero_le _
          have hkz : ∀ z ∈ S, z.1.2 = z₀.1.2 := fun z hz => by
            have h1 : labℓ z = labℓ z₀ := (mem_filter.mp hz).2.trans (mem_filter.mp hz₀).2.symm
            exact congrArg (fun a : ↥(P19S.region hd x w N1 reach ℓ r) => a.1.1.2.2) h1
          have hposz : ∀ z ∈ S, FJ.pos z.1.1 = FJ.pos z₀.1.1 := fun z hz => by
            have h1 : labℓ z = labℓ z₀ := (mem_filter.mp hz).2.trans (mem_filter.mp hz₀).2.symm
            have hsite : P15.Labels.site hd x w z.1.1.1 = P15.Labels.site hd x w z₀.1.1.1 :=
              congrArg (fun a : ↥(P19S.region hd x w N1 reach ℓ r) => a.1.1.1) h1
            have hb1 := (P15.Labels.facts hd x w L s ht hw z.1.1.1
              (mem_filter.mp (mem_filter.mp z.1.1.2).1).1).2.2.1
            have hb0 := (P15.Labels.facts hd x w L s ht hw z₀.1.1.1
              (mem_filter.mp (mem_filter.mp z₀.1.1.2).1).1).2.2.1
            have hv_eq : bb (FJ.pos z.1.1) = bb (FJ.pos z₀.1.1) :=
              hb1.symm.trans ((congrArg Prod.fst hsite).trans hb0)
            exact (bbOf_isBackbone x.P w hw).2 _ _ (hFJ_OK z.1.1).pos_le (hFJ_OK z₀.1.1).pos_le hv_eq
          refine (card_le_card_of_injOn (fun z : χℓ => z.1.1) ?_ ?_).trans (hFJ_mult (FJ.pos z₀.1.1))
          · intro z hz; exact mem_filter.mpr ⟨mem_univ _, hposz z hz⟩
          · intro z₁ h₁ z₂ h₂ heq
            exact Subtype.ext (Prod.ext heq ((hkz z₁ (mem_coe.mp h₁)).trans (hkz z₂ (mem_coe.mp h₂)).symm))
        let Jℓ : Finset χℓ := univ.filter (fun z => z.1 ∈ Iℓ ℓ)
        have hJℓ_card : (Jℓ.card : ℝ) ≤ (3 * (D0.copies d : ℝ) * C5Sh hd) *
            Real.exp ((b5N5 d / ((M0Sh hd : ℝ) * (ConcreteCA1.L.CmT : ℝ))) * r) * Z₀ := by
          have h1 : Jℓ.card ≤ (Iℓ ℓ).card := by
            have hinj : Set.InjOn Subtype.val (Jℓ : Set χℓ) := fun _ _ _ _ h => Subtype.ext h
            calc Jℓ.card = (Jℓ.image Subtype.val).card := (card_image_of_injOn hinj).symm
              _ ≤ (Iℓ ℓ).card := card_le_card fun z hz => by
                  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; exact (mem_filter.mp hy).2
          have h2 : (Iℓ ℓ).card ≤ I.card := card_le_card (filter_subset _ _)
          exact (Nat.cast_le.mpr (h1.trans h2)).trans hI
        have hsum_eq : ∀ σ, ∑ z ∈ Iℓ ℓ, Probe3LEVELS.ind (U z σ) =
            ∑ z ∈ Jℓ, Probe3LEVELS.ind (isUnretained
              ((P19S.sys hd x w s N1 reach ℓ r).prox x.P.GS P₀.K0 r)
              ((P19S.sys hd x w s N1 reach ℓ r).mR P₀.c0 r)
              (Real.exp (-(δeffSh hd) * r))
              ((P19S.sys hd x w s N1 reach ℓ r).S x.P.GS) (labℓ z) σ) := by
          intro σ
          symm
          refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
          · intro z hz; exact (mem_filter.mp hz).2
          · intro z₁ _ z₂ _ h; exact Subtype.ext h
          · intro z hz; exact ⟨⟨z, (mem_filter.mp hz).2⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
          · intro z _
            congr 1
            have hℓeq : D8.listNo x (P15.Labels.site hd x w z.1.1.1, y₀, z.1.2) = ℓ := z.2.2
            have htrans : ∀ (ℓ₁ ℓ₂ : ℕ) (_ : ℓ₁ = ℓ₂)
                (a : ↥(P19S.region hd x w N1 reach ℓ₁ r))
                (b : ↥(P19S.region hd x w N1 reach ℓ₂ r)), a.1 = b.1 →
                (isUnretained ((P19S.sys hd x w s N1 reach ℓ₁ r).prox x.P.GS P₀.K0 r)
                  ((P19S.sys hd x w s N1 reach ℓ₁ r).mR P₀.c0 r) (Real.exp (-(δeffSh hd) * r))
                  ((P19S.sys hd x w s N1 reach ℓ₁ r).S x.P.GS) a σ ↔
                 isUnretained ((P19S.sys hd x w s N1 reach ℓ₂ r).prox x.P.GS P₀.K0 r)
                  ((P19S.sys hd x w s N1 reach ℓ₂ r).mR P₀.c0 r) (Real.exp (-(δeffSh hd) * r))
                  ((P19S.sys hd x w s N1 reach ℓ₂ r).S x.P.GS) b σ) := by
              rintro _ _ rfl a b he; rw [Subtype.ext he]
            refine propext ⟨fun hun => ?_, fun ⟨_, _, _, hα', hun⟩ => ?_⟩
            · obtain ⟨hR, hreg, hm, hα⟩ := z.2.1
              have hα_list : (⟨(P15.Labels.site hd x w z.1.1.1, y₀, z.1.2), hm⟩ : ↥(D8.potential x P₀ reach r)) ∈
                  P19S.region hd x w N1 reach (D8.listNo x (P15.Labels.site hd x w z.1.1.1, y₀, z.1.2)) r := by
                rwa [hℓeq]
              refine ⟨hR, hreg, hm, hα_list, ?_⟩
              exact (htrans _ _ hℓeq ⟨_, hα_list⟩ (labℓ z) rfl).mpr hun
            · exact (htrans _ _ hℓeq ⟨_, hα'⟩ (labℓ z) rfl).mp hun
        simp_rw [hsum_eq]
        exact (n14Inst hd).choose_spec.choose_spec.2.2 x.V x.P.GS x.P.GS_degree_le r hr14 Z₀ hZ1
          (P19S.sys hd x w s N1 reach ℓ r) labℓ (P19S.sys_ok hd x w s le_rfl reach ℓ r) hmultℓ
          ν hν hν1 hac Jℓ hJℓ_card
      calc ∑ σ, ν σ * ∑ z ∈ I, Probe3LEVELS.ind (U z σ)
          ≤ ∑ σ, ν σ * ∑ ℓ ∈ P19S.listSet d reach, ∑ z ∈ Iℓ ℓ, Probe3LEVELS.ind (U z σ) :=
            sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hsplit σ) (hν σ)
        _ = ∑ ℓ ∈ P19S.listSet d reach, ∑ σ, ν σ * ∑ z ∈ Iℓ ℓ, Probe3LEVELS.ind (U z σ) := by
            simp_rw [mul_sum]; exact sum_comm
        _ ≤ ∑ _ℓ ∈ P19S.listSet d reach,
              C14Sh hd * Real.exp (-(c14Sh hd) * r) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) :=
            sum_le_sum hperL
        _ = ((P19S.listSet d reach).card : ℝ) *
              (C14Sh hd * Real.exp (-(c14Sh hd) * r) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (9 * ((d : ℝ) + 2) ^ 2 * Real.exp ((Real.log ((d : ℝ) + 2) + 1) * reach)) *
              (C14Sh hd * Real.exp (-(c14Sh hd) * r) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) :=
            mul_le_mul_of_nonneg_right (exp_card_listSet hd reach)
              (mul_nonneg (mul_nonneg (C14Sh_nonneg hd) (Real.exp_pos _).le) hZK0)
        _ = C14_eff * Real.exp (-(c14Sh hd) * r) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
            unfold C14_eff C14BaseSh; ring
    -- Apply `lvn15_nonroot` at `M = 4, Nstar = N1, g = reach`
    have h15_app := (lv15Inst hd).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
      D0.initialCap (by change 1 ≤ D0.initialCap; decide)
      (D0.copies d : ℝ) C13_eff ((b2N13 d : ℝ) * D0.markLoss hd) C14_eff (c14Sh hd)
      (3 * (D0.copies d : ℝ) * C5Sh hd) (b5N5 d / ((M0Sh hd : ℝ) * (ConcreteCA1.L.CmT : ℝ))) (δeffSh hd)
      (Nat.cast_nonneg _) hC13_eff_nn (mul_nonneg (Nat.cast_nonneg _) (D0.markLoss_pos hd).le)
      (mul_nonneg (mul_nonneg (by positivity) (C14Sh_nonneg hd)) (Real.exp_pos _).le)
      le_rfl le_rfl
      x.V x.P.GS x.P.GS_degree_le bb x.t (bbOf_isBackbone x.P w hw)
      FJ reach 4 N1 r le_rfl (by omega) hFJ_OK hFJ_mult
      ν hν hν1 hac (fun i σ => ell i.1 σ) Rec sel sz U (Real.exp (-(δeffSh hd) * r))
      (fun σ i hR hell _ => hsel_all σ i hR hell)
      (fun q => (sum_le_sum fun i _ => Probe3LEVELS.ind_mono fun h => h.1).trans (hsz_all q))
      (fun q => sum_nonneg fun u _ => recSz_nonneg (q u))
      hN13_ok (Real.exp_pos _).le le_rfl hA3pt hN14_ok
    -- Bound the `Cn15` prefactor by `C_word hd * exp (Cg_word hd * reach)`
    have h4ct : (1 / 2 - 1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hκ_eq4 : Probe3LEVELS.kappa0
        (c1N9 d (1 / 2 - 1 / ((4 : ℕ) : ℝ)) (epsSh hd))
        (c2N9 d (1 / 2 - 1 / ((4 : ℕ) : ℝ)) ConcreteCA1.L.CmT 1 (epsSh hd))
        (c2N9 d (1 / 2 - 1 / ((4 : ℕ) : ℝ)) ConcreteCA1.L.CmT (1 / (M0Sh hd : ℝ)) (epsSh hd))
        ((b2N13 d : ℝ) * D0.markLoss hd) (b5N5 d) (δeffSh hd) (c14Sh hd)
        ConcreteCA1.L.CmT D0.initialCap (M0Sh hd) = κ_sh hd := by
      unfold κ_sh; rw [h4ct]
    rw [hκ_eq4] at h15_app
    refine h15_app.trans ?_
    have hneg_eq : -(κ_sh hd) * (r : ℝ) = -(κ_sh hd * (r : ℝ)) := by ring
    change _ * Real.exp (-(κ_sh hd) * (r : ℝ)) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) ≤ _
    rw [hneg_eq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hZK0
    -- Factor out `exp (Cg_word hd * reach)` from `Cn15`
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hld0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
    have hld1 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [hd0])
    have hld2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith only [hd0])
    let E2 := Real.exp (2 * Real.log d * reach)
    let E13 := Real.exp ((Real.log ((d : ℝ) + 2) + Real.log ((d : ℝ) + 1) + 1) * reach)
    let E14 := Real.exp ((Real.log ((d : ℝ) + 2) + 1) * reach)
    let Eall := Real.exp (Cg_word hd * reach)
    have h1E : (1 : ℝ) ≤ Eall := Real.one_le_exp (mul_nonneg (Cg_word_nonneg hd) (Nat.cast_nonneg _))
    have hE2_le : E2 ≤ Eall := Real.exp_le_exp.mpr (by unfold Cg_word; nlinarith only [hld0, hld1, hld2, Nat.cast_nonneg (α := ℝ) reach])
    have hE13_le : E13 ≤ Eall := Real.exp_le_exp.mpr (by unfold Cg_word; nlinarith only [hld0, hld1, hld2, Nat.cast_nonneg (α := ℝ) reach])
    have hE14_le : E14 ≤ Eall := Real.exp_le_exp.mpr (by unfold Cg_word; nlinarith only [hld0, hld1, hld2, Nat.cast_nonneg (α := ℝ) reach])
    have hE2E13 : E2 * E13 = Eall := by
      rw [← Real.exp_add]; congr 1; unfold Cg_word; ring
    have hdpow : (d : ℝ) ^ (2 * (reach + 3 + 1)) = (d : ℝ) ^ 8 * E2 := by
      rw [show 2 * (reach + 3 + 1) = 8 + 2 * reach by omega, pow_add, P19S.pow_exp _ hd0 (2 * reach)]
      congr 2; push_cast; ring
    have hC15_le : Probe3LEVELS.Cn15 (D0.copies d : ℝ) (C5Sh hd) (C1Sh hd)
          (C2Sh hd * (d : ℝ) ^ (2 * (reach + 3 + 1))) (C3Sh hd * (d : ℝ) ^ (2 * (reach + 3 + 1)))
          (D0.copies d : ℝ) C13_eff C14_eff ≤
        Probe3LEVELS.Cn15 (D0.copies d : ℝ) (C5Sh hd) (C1Sh hd)
          (C2Sh hd * (d : ℝ) ^ 8) (C3Sh hd * (d : ℝ) ^ 8)
          (D0.copies d : ℝ) (C13BaseSh hd) (C14BaseSh hd) * Eall := by
      obtain ⟨hC5, hC1, hC2, hC3⟩ := lv15Inst_nonneg hd
      have hC13b : 0 ≤ C13BaseSh hd := mul_nonneg (by unfold CidxSh; positivity) (D0.recordConst_nonneg hd)
      have hC14b : 0 ≤ C14BaseSh hd := mul_nonneg (by positivity) (C14Sh_nonneg hd)
      have hm0 : (0 : ℝ) ≤ (D0.copies d : ℝ) := Nat.cast_nonneg _
      have hd8 : (0 : ℝ) ≤ (d : ℝ) ^ 8 := by positivity
      unfold Probe3LEVELS.Cn15
      rw [hdpow]
      change _ ≤ _ * Eall
      have hC13_eq : C13_eff = C13BaseSh hd * E13 := rfl
      have hC14_eq : C14_eff = C14BaseSh hd * E14 := rfl
      rw [hC13_eq, hC14_eq]
      have hterm1 : (D0.copies d : ℝ) * C5Sh hd / 2 + 9 * C1Sh hd * (D0.copies d : ℝ) * C5Sh hd +
          12 * (C2Sh hd * ((d : ℝ) ^ 8 * E2)) ≤
          ((D0.copies d : ℝ) * C5Sh hd / 2 + 9 * C1Sh hd * (D0.copies d : ℝ) * C5Sh hd +
            12 * (C2Sh hd * (d : ℝ) ^ 8)) * Eall := by
        have hpos1 : 0 ≤ (D0.copies d : ℝ) * C5Sh hd / 2 + 9 * C1Sh hd * (D0.copies d : ℝ) * C5Sh hd := by positivity
        have h1' := mul_le_mul_of_nonneg_left h1E hpos1
        have h2' := mul_le_mul_of_nonneg_left hE2_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hC2) hd8)
        linarith only [h1', h2']
      have hterm2 : 18 * C1Sh hd * (D0.copies d : ℝ) * (C13BaseSh hd * E13) +
          24 * (C2Sh hd * ((d : ℝ) ^ 8 * E2)) +
          24 * (C2Sh hd * ((d : ℝ) ^ 8 * E2)) * (C13BaseSh hd * E13) ≤
          (18 * C1Sh hd * (D0.copies d : ℝ) * C13BaseSh hd + 24 * (C2Sh hd * (d : ℝ) ^ 8) +
            24 * (C2Sh hd * (d : ℝ) ^ 8) * C13BaseSh hd) * Eall := by
        have hA : 18 * C1Sh hd * (D0.copies d : ℝ) * (C13BaseSh hd * E13) ≤
            (18 * C1Sh hd * (D0.copies d : ℝ) * C13BaseSh hd) * Eall := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hE13_le (by positivity)
        have hB : 24 * (C2Sh hd * ((d : ℝ) ^ 8 * E2)) ≤ (24 * (C2Sh hd * (d : ℝ) ^ 8)) * Eall := by
          have : 24 * (C2Sh hd * ((d : ℝ) ^ 8 * E2)) = (24 * (C2Sh hd * (d : ℝ) ^ 8)) * E2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hE2_le (by positivity)
        have hC : 24 * (C2Sh hd * ((d : ℝ) ^ 8 * E2)) * (C13BaseSh hd * E13) =
            (24 * (C2Sh hd * (d : ℝ) ^ 8) * C13BaseSh hd) * Eall := by
          rw [← hE2E13]; ring
        linarith only [hA, hB, hC]
      have hterm3 : 18 * C1Sh hd * (D0.copies d : ℝ) * C5Sh hd +
          24 * (C3Sh hd * ((d : ℝ) ^ 8 * E2)) ≤
          (18 * C1Sh hd * (D0.copies d : ℝ) * C5Sh hd + 24 * (C3Sh hd * (d : ℝ) ^ 8)) * Eall := by
        have hA : 18 * C1Sh hd * (D0.copies d : ℝ) * C5Sh hd ≤
            (18 * C1Sh hd * (D0.copies d : ℝ) * C5Sh hd) * Eall :=
          le_mul_of_one_le_right (by positivity) h1E
        have hB : 24 * (C3Sh hd * ((d : ℝ) ^ 8 * E2)) ≤ (24 * (C3Sh hd * (d : ℝ) ^ 8)) * Eall := by
          have : 24 * (C3Sh hd * ((d : ℝ) ^ 8 * E2)) = (24 * (C3Sh hd * (d : ℝ) ^ 8)) * E2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hE2_le (by positivity)
        linarith only [hA, hB]
      have hterm4 : 9 * (D0.copies d : ℝ) * C5Sh hd + 3 * (C14BaseSh hd * E14) ≤
          (9 * (D0.copies d : ℝ) * C5Sh hd + 3 * C14BaseSh hd) * Eall := by
        have hA : 9 * (D0.copies d : ℝ) * C5Sh hd ≤ (9 * (D0.copies d : ℝ) * C5Sh hd) * Eall :=
          le_mul_of_one_le_right (by positivity) h1E
        have hB : 3 * (C14BaseSh hd * E14) ≤ (3 * C14BaseSh hd) * Eall := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hE14_le (by positivity)
        linarith only [hA, hB]
      linarith only [hterm1, hterm2, hterm3, hterm4]
    exact hC15_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · -- Finite range `r < r14Sh hd`: split `Aval(ell)^2 + |Eval| ≤ (Aval(R)^2 + |Eval|) + 9 * ind(r < R ∧ ell ≤ r)`
    have hrlt : r < r14Sh hd := Nat.lt_of_not_ge hr14
    have hsplit_pt : ∀ (i : ι) (σ : x.V → Bool),
        rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ ^ 2 +
            |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap FJ r i σ| ≤
          (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i _ => FJ.R i) i σ ^ 2 +
            |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap FJ r i σ|) +
          9 * Probe3LEVELS.ind (r < FJ.R i ∧ ell i.1 σ ≤ r) := by
      intro i σ
      by_cases hcond : r < FJ.R i ∧ ell i.1 σ ≤ r
      · rw [Probe3LEVELS.ind_true hcond, mul_one]
        have hD : |Probe3LEVELS.Dlev (rowS x.P.GS bb FJ r) i σ| ≤ 3 := by
          unfold Probe3LEVELS.Dlev
          rw [Fin.sum_univ_three]
          have h0 := SCLevels.rowS_abs_le_one x.P.GS hd bb FJ r (i, 0) σ
          have h1 := SCLevels.rowS_abs_le_one x.P.GS hd bb FJ r (i, 1) σ
          have h2 := SCLevels.rowS_abs_le_one x.P.GS hd bb FJ r (i, 2) σ
          exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith only [h0, h1, h2]))
        have hA_le : |rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ| ≤ 3 := by
          unfold rowA Probe3LEVELS.Aval
          rw [abs_mul, abs_mul, Probe3LEVELS.ind_true hcond.1, abs_one, one_mul]
          have hdiff : |Probe3LEVELS.ind (ell i.1 σ ≤ r) -
              Probe3LEVELS.ind (Geo3.capHi x.P.GS bb ConcreteCA1.L.CmT (FJ.pos i) ≤ (r : ℕ∞))| ≤ 1 := by
            rw [Probe3LEVELS.ind_true hcond.2]
            by_cases hH : Geo3.capHi x.P.GS bb ConcreteCA1.L.CmT (FJ.pos i) ≤ (r : ℕ∞) <;>
              simp [Probe3LEVELS.ind, hH]
          exact (mul_le_mul hdiff hD (abs_nonneg _) zero_le_one).trans (by norm_num)
        have hA2 : rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ ^ 2 ≤ 9 := by
          nlinarith only [hA_le, sq_abs (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ), abs_nonneg (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ)]
        linarith only [hA2, sq_nonneg (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i _ => FJ.R i) i σ)]
      · rw [Probe3LEVELS.ind_false hcond, mul_zero, add_zero]
        have hA_eq : rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ =
            rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i _ => FJ.R i) i σ := by
          unfold rowA Probe3LEVELS.Aval
          by_cases hR : r < FJ.R i
          · have hnot : ¬ (ell i.1 σ ≤ r) := fun h => hcond ⟨hR, h⟩
            have hnotR : ¬ (FJ.R i ≤ r) := by omega
            simp [Probe3LEVELS.ind, hR, hnot, hnotR]
          · simp [Probe3LEVELS.ind, hR]
        rw [hA_eq]
    -- Part 1: `Aval(R)^2 + |Eval|` via `Probe3LEVELS.n15_low`
    have hLpos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hC5p := (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)).choose_spec.1
    have hN5' := (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)).choose_spec.2
    have hN5m : ∀ h : ℕ, ∑ p : Fin (x.t + 1),
        Probe3LEVELS.ind (Geo3.aMinus x.P.GS bb p.val ≤ (h : ℕ∞)) ≤
          C5LowSh hd * Real.exp (b5N5 d * h) * Z₀ := fun h => by
      have hexp := Probe3LEVELS.n5_exp_of_poly hC5p hd1 hZ0 hLpos (fun k => (hN5' x.V x.P.GS x.P.GS_degree_le bb x.t (bbOf_isBackbone x.P w hw) k).1)
      have hsf : ∑ p : Fin (x.t + 1), Probe3LEVELS.ind (Geo3.aMinus x.P.GS bb p.val ≤ (h : ℕ∞)) =
          (capCntM x.P.GS bb x.t h : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Probe3LEVELS.ind (Geo3.aMinus x.P.GS bb i ≤ (h : ℕ∞))),
          capCntM, ← Finset.sum_boole]
        refine sum_congr rfl fun i _ => ?_
        by_cases hc : Geo3.aMinus x.P.GS bb i ≤ (h : ℕ∞) <;> simp [Probe3LEVELS.ind, hc]
      rw [hsf]
      have hrate : 2 * Real.log d + Real.log d = b5N5 d := by unfold b5N5; ring
      simpa [C5LowSh, hrate] using hexp h
    have hN5p : ∀ h : ℕ, ∑ p : Fin (x.t + 1),
        Probe3LEVELS.ind (Geo3.aPlus x.P.GS bb x.t p.val ≤ (h : ℕ∞)) ≤
          C5LowSh hd * Real.exp (b5N5 d * h) * Z₀ := fun h => by
      have hexp := Probe3LEVELS.n5_exp_of_poly hC5p hd1 hZ0 hLpos (fun k => (hN5' x.V x.P.GS x.P.GS_degree_le bb x.t (bbOf_isBackbone x.P w hw) k).2)
      have hsf : ∑ p : Fin (x.t + 1), Probe3LEVELS.ind (Geo3.aPlus x.P.GS bb x.t p.val ≤ (h : ℕ∞)) =
          (capCntP x.P.GS bb x.t h : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Probe3LEVELS.ind (Geo3.aPlus x.P.GS bb x.t i ≤ (h : ℕ∞))),
          capCntP, ← Finset.sum_boole]
        refine sum_congr rfl fun i _ => ?_
        by_cases hc : Geo3.aPlus x.P.GS bb x.t i ≤ (h : ℕ∞) <;> simp [Probe3LEVELS.ind, hc]
      rw [hsf]
      have hrate : 2 * Real.log d + Real.log d = b5N5 d := by unfold b5N5; ring
      simpa [C5LowSh, hrate] using hexp h
    let piv : ι → Fin (x.t + 1) := fun i => ⟨FJ.pos i, Nat.lt_succ_of_le (hFJ_OK i).pos_le⟩
    have hmult_piv : ∀ p : Fin (x.t + 1), ∑ i : ι, Probe3LEVELS.ind (piv i = p) ≤ (D0.copies d : ℝ) := by
      intro p
      have h1 : ∑ i : ι, Probe3LEVELS.ind (piv i = p) =
          (((univ : Finset ι).filter fun i => FJ.pos i = p.val).card : ℝ) := by
        rw [← Finset.sum_boole]
        refine sum_congr rfl fun i _ => ?_
        have heq : (piv i = p) ↔ (FJ.pos i = p.val) := Fin.ext_iff
        by_cases h : FJ.pos i = p.val <;> simp [Probe3LEVELS.ind, heq, h]
      rw [h1]; exact_mod_cast hFJ_mult p.val
    have hlow1 := Probe3LEVELS.n15_low (Z := x.V) (ι := ι) (P := Fin (x.t + 1))
      (by change 0 < ConcreteCA1.L.CmT; decide) (by change 0 < D0.initialCap; decide)
      (C5LowSh_nonneg hd) (by unfold b5N5; positivity) (Nat.cast_nonneg (D0.copies d)) hZ0
      ν hν hν1 r piv (fun p => Geo3.aMinus x.P.GS bb p.val) (fun p => Geo3.aPlus x.P.GS bb x.t p.val)
      (fun i => FJ.R i) (fun i _ => FJ.R i) (fun z σ => rowS x.P.GS bb FJ r z σ)
      hN5m hN5p hmult_piv (fun z σ => SCLevels.rowS_abs_le_one x.P.GS hd bb FJ r z σ)
      (fun _ _ hR => hR)
    have hlow_m := Probe3LEVELS.low_level_const (b := b5N5 d / (ConcreteCA1.L.CmT : ℝ)) (κ := max (κ_sh hd) 0)
      (by unfold b5N5; positivity) (le_max_right _ _) hrlt.le
    have hlow_p := Probe3LEVELS.low_level_const (b := b5N5 d / (D0.initialCap : ℝ)) (κ := max (κ_sh hd) 0)
      (by unfold b5N5; positivity) (le_max_right _ _) hrlt.le
    have hκ_eq : max (κ_sh hd) 0 = κ_sh hd := max_eq_left hκpos.le
    have hpart1 : ∑ σ, ν σ * ∑ i : ι,
          (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i _ => FJ.R i) i σ ^ 2 +
            |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap FJ r i σ|) ≤
        ((D0.copies d : ℝ) * C5LowSh hd *
          (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
            3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd))) *
          Real.exp (-(κ_sh hd * r)) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
      have h1 : ∑ σ, ν σ * ∑ i : ι,
            (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i _ => FJ.R i) i σ ^ 2 +
              |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap FJ r i σ|) ≤
          (D0.copies d : ℝ) * C5LowSh hd *
            (9 * Real.exp (b5N5 d / (ConcreteCA1.L.CmT : ℝ) * r) +
              3 * Real.exp (b5N5 d / (D0.initialCap : ℝ) * r)) * Z₀ := hlow1
      have h2 : 9 * Real.exp (b5N5 d / (ConcreteCA1.L.CmT : ℝ) * r) +
            3 * Real.exp (b5N5 d / (D0.initialCap : ℝ) * r) ≤
          (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
            3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd)) *
            Real.exp (-(κ_sh hd * r)) := by
        rw [show -(κ_sh hd * (r : ℝ)) = -(max (κ_sh hd) 0) * (r : ℝ) by rw [hκ_eq]; ring]
        linarith only [hlow_m, hlow_p]
      have hmC : 0 ≤ (D0.copies d : ℝ) * C5LowSh hd := mul_nonneg (Nat.cast_nonneg _) (C5LowSh_nonneg hd)
      calc _ ≤ (D0.copies d : ℝ) * C5LowSh hd *
                (9 * Real.exp (b5N5 d / (ConcreteCA1.L.CmT : ℝ) * r) +
                  3 * Real.exp (b5N5 d / (D0.initialCap : ℝ) * r)) * Z₀ := h1
        _ ≤ (D0.copies d : ℝ) * C5LowSh hd *
              ((9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
                3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd)) *
                Real.exp (-(κ_sh hd * r))) * Z₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hmC) hZ0
        _ ≤ _ := by
            have hfac_nn : 0 ≤ ((D0.copies d : ℝ) * C5LowSh hd *
                (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
                  3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd))) *
                Real.exp (-(κ_sh hd * r)) := by positivity
            calc (D0.copies d : ℝ) * C5LowSh hd *
                  ((9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
                    3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd)) *
                    Real.exp (-(κ_sh hd * r))) * Z₀
                = ((D0.copies d : ℝ) * C5LowSh hd *
                    (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
                      3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd))) *
                    Real.exp (-(κ_sh hd * r)) * Z₀ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK0) hfac_nn
    -- Part 2: `9 * ∑ σ, ν σ * ∑ i, ind (r < FJ.R i ∧ ell i σ ≤ r)` via `hN13_ok`
    have hent_nn : 0 ≤ SCProb.entR ν Rec := P19S.entR_nonneg' ν hν hν1 Rec
    have hlow_rec := Probe3LEVELS.low_level_const
      (b := (b2N13 d : ℝ) * D0.markLoss hd) (κ := max (κ_sh hd) 0)
      (mul_nonneg (Nat.cast_nonneg _) (D0.markLoss_pos hd).le) (le_max_right _ _) hrlt.le
    have hE13_le_word : Real.exp ((Real.log ((d : ℝ) + 2) + Real.log ((d : ℝ) + 1) + 1) * reach) ≤
        Real.exp (Cg_word hd * reach) :=
      Real.exp_le_exp.mpr (by
        have hld : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
        unfold Cg_word; nlinarith only [hld, Nat.cast_nonneg (α := ℝ) reach])
    have hpart2 : ∑ σ, ν σ * ∑ i : ι, 9 * Probe3LEVELS.ind (r < FJ.R i ∧ ell i.1 σ ≤ r) ≤
        (9 * (D0.copies d : ℝ) * C13BaseSh hd *
          Real.exp (((b2N13 d : ℝ) * D0.markLoss hd + max (κ_sh hd) 0) * r14Sh hd)) *
          Real.exp (Cg_word hd * reach) * Real.exp (-(κ_sh hd * r)) *
          (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
      have hsel_sum : ∀ σ, ∑ i : ι, 9 * Probe3LEVELS.ind (r < FJ.R i ∧ ell i.1 σ ≤ r) ≤
          9 * (D0.copies d : ℝ) * sz (Rec σ) := fun σ => by
        rw [← mul_sum, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (sum_le_sum fun i _ => Probe3LEVELS.ind_mono fun h => hsel_all σ i h.1 h.2).trans
          (hsz_all (Rec σ))
      have h1 : ∑ σ, ν σ * ∑ i : ι, 9 * Probe3LEVELS.ind (r < FJ.R i ∧ ell i.1 σ ≤ r) ≤
          9 * (D0.copies d : ℝ) * (∑ σ, ν σ * sz (Rec σ)) := by
        calc _ ≤ ∑ σ, ν σ * (9 * (D0.copies d : ℝ) * sz (Rec σ)) :=
              sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hsel_sum σ) (hν σ)
          _ = 9 * (D0.copies d : ℝ) * ∑ σ, ν σ * sz (Rec σ) := by
              rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
      have h2 : ∑ σ, ν σ * sz (Rec σ) ≤
          C13_eff * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) :=
        (le_add_of_nonneg_right hent_nn).trans hN13_ok
      have h3 : C13_eff ≤ C13BaseSh hd * Real.exp (Cg_word hd * reach) :=
        mul_le_mul_of_nonneg_left hE13_le_word
          (mul_nonneg (by unfold CidxSh; positivity) (D0.recordConst_nonneg hd))
      have h4 : Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) ≤
          Real.exp (((b2N13 d : ℝ) * D0.markLoss hd + max (κ_sh hd) 0) * r14Sh hd) *
            Real.exp (-(κ_sh hd * r)) := by
        rw [show -(κ_sh hd * (r : ℝ)) = -(max (κ_sh hd) 0) * (r : ℝ) by rw [hκ_eq]; ring]
        exact hlow_rec
      have hC13Base_nn : 0 ≤ C13BaseSh hd :=
        mul_nonneg (by unfold CidxSh; positivity) (D0.recordConst_nonneg hd)
      calc _ ≤ 9 * (D0.copies d : ℝ) * (C13_eff * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
                (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ 9 * (D0.copies d : ℝ) *
              ((C13BaseSh hd * Real.exp (Cg_word hd * reach)) *
                (Real.exp (((b2N13 d : ℝ) * D0.markLoss hd + max (κ_sh hd) 0) * r14Sh hd) *
                  Real.exp (-(κ_sh hd * r))) *
                (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hZK0) (by positivity)
            exact mul_le_mul h3 h4 (Real.exp_pos _).le (mul_nonneg hC13Base_nn (Real.exp_pos _).le)
        _ = _ := by ring
    -- Combine Parts 1 and 2
    have h1_le_Ew : (1 : ℝ) ≤ Real.exp (Cg_word hd * reach) :=
      Real.one_le_exp (mul_nonneg (Cg_word_nonneg hd) (Nat.cast_nonneg _))
    have htot : ∑ σ, ν σ * ∑ i : ι,
          (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i σ => ell i.1 σ) i σ ^ 2 +
            |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap FJ r i σ|) ≤
        (∑ σ, ν σ * ∑ i : ι,
          (rowA x.P.GS bb ConcreteCA1.L.CmT FJ r (fun i _ => FJ.R i) i σ ^ 2 +
            |rowE x.P.GS bb x.t ConcreteCA1.L.CmT D0.initialCap FJ r i σ|)) +
        ∑ σ, ν σ * ∑ i : ι, 9 * Probe3LEVELS.ind (r < FJ.R i ∧ ell i.1 σ ≤ r) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun σ _ => ?_
      rw [← mul_add, ← sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsplit_pt i σ) (hν σ)
    refine htot.trans ((add_le_add hpart1 hpart2).trans ?_)
    have hlowN5_nn : 0 ≤ (D0.copies d : ℝ) * C5LowSh hd *
        (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
          3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd)) := by
      have := C5LowSh_nonneg hd; positivity
    have hA1 : ((D0.copies d : ℝ) * C5LowSh hd *
          (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
            3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd))) *
          Real.exp (-(κ_sh hd * r)) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) ≤
        ((D0.copies d : ℝ) * C5LowSh hd *
          (9 * Real.exp ((b5N5 d / (ConcreteCA1.L.CmT : ℝ) + max (κ_sh hd) 0) * r14Sh hd) +
            3 * Real.exp ((b5N5 d / (D0.initialCap : ℝ) + max (κ_sh hd) 0) * r14Sh hd))) *
          Real.exp (Cg_word hd * reach) * Real.exp (-(κ_sh hd * r)) *
          (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
      have := le_mul_of_one_le_right hlowN5_nn h1_le_Ew
      gcongr
    refine (add_le_add hA1 le_rfl).trans ?_
    rw [← add_mul, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (Real.exp_pos _).le) hZK0

/-- **Shifted `(N15)` summed over all prescribed words `y ∈ (rp.F.T i).S` of length `≤ reach` on
`muC x.P.GS d`** (at `d`-only constants `C_sh hd, Cg_sh hd, κ_sh hd`). -/
theorem shifted_n15_all_muC (hδ : D0.markLoss hd ≤ δcapSh hd)
    (x : Instc d) (w : Word d x.t) (L : Plan d) (s : D6.Status x)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hCp : D0.initialCap ≤ L.Cp) (hCm : L.Cm = ConcreteCA1.L.CmT)
    (n o reach start r : ℕ)
    (hstart : 4 * (1 + reach) + D0.firstTest hd ≤ start) (hsr : start ≤ r)
    (ν : (x.V → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, SCCutsPre.muC x.P.GS d σ = 0 → ν σ = 0) :
    let rp := D6.auxiliary x w L s
    let J := winLongRows rp n o
    ∑ σ, ν σ * ∑ i ∈ J, ∑ y ∈ ((rp.F.T i).S).filter (fun y => y.length ≤ reach),
        (rowA x.P.GS (bbOf x.P w) L.Cm { rp.F with y := fun _ => y } r
            (firstAux hd x w L s start reach) i σ ^ 2 +
          |rowE x.P.GS (bbOf x.P w) x.t L.Cm L.Cp { rp.F with y := fun _ => y } r i σ|) ≤
      C_sh hd * Real.exp (Cg_sh hd * reach) * Real.exp (-(κ_sh hd * r)) *
        (zN5 x.P.GS d (bbList (bbOf x.P w) x.t) + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
  dsimp only
  set rp := D6.auxiliary x w L s
  set J := winLongRows rp n o
  set bb := bbOf x.P w
  set Z₀ := zN5 x.P.GS d (bbList bb x.t)
  have hZ0 : 0 ≤ Z₀ := zero_le_one.trans (zN5_ge_one x.P.GS hd x.P.GS_degree_le _)
  have hK0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC x.P.GS d) :=
    SCProb.kl_nonneg_of_le ν _ hν (muC_nonneg x.P.GS hd) hac (by rw [muC_sum x.P.GS hd, hν1])
  have hswap : ∀ σ, ∑ i ∈ J, ∑ y ∈ ((rp.F.T i).S).filter (fun y => y.length ≤ reach),
        (rowA x.P.GS bb L.Cm { rp.F with y := fun _ => y } r
            (firstAux hd x w L s start reach) i σ ^ 2 +
          |rowE x.P.GS bb x.t L.Cm L.Cp { rp.F with y := fun _ => y } r i σ|) =
      ∑ y₀ ∈ wordsLe d reach, ∑ i ∈ J.filter (fun i => y₀ ∈ (rp.F.T i).S),
        (rowA x.P.GS bb L.Cm { rp.F with y := fun _ => y₀ } r
            (firstAux hd x w L s start reach) i σ ^ 2 +
          |rowE x.P.GS bb x.t L.Cm L.Cp { rp.F with y := fun _ => y₀ } r i σ|) := by
    intro σ
    have h1 : ∀ i ∈ J, ∑ y ∈ ((rp.F.T i).S).filter (fun y => y.length ≤ reach),
          (rowA x.P.GS bb L.Cm { rp.F with y := fun _ => y } r
              (firstAux hd x w L s start reach) i σ ^ 2 +
            |rowE x.P.GS bb x.t L.Cm L.Cp { rp.F with y := fun _ => y } r i σ|) =
        ∑ y₀ ∈ wordsLe d reach, if y₀ ∈ (rp.F.T i).S then
          (rowA x.P.GS bb L.Cm { rp.F with y := fun _ => y₀ } r
              (firstAux hd x w L s start reach) i σ ^ 2 +
            |rowE x.P.GS bb x.t L.Cm L.Cp { rp.F with y := fun _ => y₀ } r i σ|) else 0 := by
      intro i _
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext y; simp [mem_wordsLe_iff, and_comm]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun y₀ _ => (sum_filter _ _).symm
  calc ∑ σ, ν σ * ∑ i ∈ J, ∑ y ∈ ((rp.F.T i).S).filter (fun y => y.length ≤ reach),
        (rowA x.P.GS bb L.Cm { rp.F with y := fun _ => y } r
            (firstAux hd x w L s start reach) i σ ^ 2 +
          |rowE x.P.GS bb x.t L.Cm L.Cp { rp.F with y := fun _ => y } r i σ|)
      = ∑ y₀ ∈ wordsLe d reach, ∑ σ, ν σ * ∑ i ∈ J.filter (fun i => y₀ ∈ (rp.F.T i).S),
          (rowA x.P.GS bb L.Cm { rp.F with y := fun _ => y₀ } r
              (firstAux hd x w L s start reach) i σ ^ 2 +
            |rowE x.P.GS bb x.t L.Cm L.Cp { rp.F with y := fun _ => y₀ } r i σ|) := by
          simp_rw [hswap, mul_sum]; exact sum_comm
    _ ≤ ∑ _y₀ ∈ wordsLe d reach,
          C_word hd * Real.exp (Cg_word hd * reach) * Real.exp (-(κ_sh hd * r)) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) :=
        sum_le_sum fun y₀ hy₀ => shifted_n15_word_muC hd hδ x w L s ht hw hCp hCm n o reach start r y₀
          hstart hsr ((mem_wordsLe_iff d reach y₀).mp hy₀) ν hν hν1 hac
    _ = ((wordsLe d reach).card : ℝ) *
          (C_word hd * Real.exp (Cg_word hd * reach) * Real.exp (-(κ_sh hd * r)) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.exp (Real.log ((d : ℝ) + 1) * reach)) *
          (C_word hd * Real.exp (Cg_word hd * reach) * Real.exp (-(κ_sh hd * r)) *
            (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d))) :=
        mul_le_mul_of_nonneg_right (exp_card_wordsLe hd reach)
          (mul_nonneg (mul_nonneg (mul_nonneg (C_word_nonneg hd) (Real.exp_pos _).le)
            (Real.exp_pos _).le) (by linarith only [hZ0, hK0]))
    _ = C_sh hd * Real.exp (Cg_sh hd * reach) * Real.exp (-(κ_sh hd * r)) *
          (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by
        have hce : Real.exp (Real.log ((d : ℝ) + 1) * reach) * Real.exp (Cg_word hd * reach) =
            Real.exp (Cg_sh hd * reach) := by
          rw [← Real.exp_add]; congr 1; unfold Cg_sh Cg_word; ring
        unfold C_sh
        calc (2 * Real.exp (Real.log ((d : ℝ) + 1) * reach)) *
              (C_word hd * Real.exp (Cg_word hd * reach) * Real.exp (-(κ_sh hd * r)) *
                (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)))
            = (2 * C_word hd) * (Real.exp (Real.log ((d : ℝ) + 1) * reach) * Real.exp (Cg_word hd * reach)) *
                Real.exp (-(κ_sh hd * r)) * (Z₀ + SCProb.kl ν (SCCutsPre.muC x.P.GS d)) := by ring
          _ = _ := by rw [hce]

/-- **Shifted `(N15)` lifted to `SCB26.jointLaw2`** via `ConcreteEU4.N.kl_lift_jointLaw2`, for ANY
prescription family `pres i ⊆ (rp.F.T i).S.filter (·.length ≤ reach)` and any `D6.Grid` /
`D6.hidden` / `D0.path`. Discharges `SCStops.Sys.N15Iface` for both `obs` (`reach = g + Dc`) and
`presU5` (`reach = g`). -/
theorem shifted_n15_jointLaw2 {m : ℕ} (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hδ : D0.markLoss hd ≤ δcapSh hd)
    (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (τ : SCB26.PhiEnv (D6.Grid (plan hd Q ε h) p x) (D6.hidden x (plan hd Q ε h) p).toV2)
    (n o reach start r : ℕ)
    (hstart : 4 * (1 + reach) + D0.firstTest hd ≤ start) (hsr : start ≤ r)
    (pres : D6.Index d x.t → Finset (Wd d))
    (hpres : ∀ i ∈ winLongRows (D6.auxiliary x w (plan hd Q ε h)
        (D6.readStatus x (plan hd Q ε h) p τ)) n o,
      ∀ y ∈ pres i, y ∈ ((D6.auxiliary x w (plan hd Q ε h)
        (D6.readStatus x (plan hd Q ε h) p τ)).F.T i).S ∧ y.length ≤ reach)
    (ν : Finset x.V × Finset x.V → ℝ)
    (hν : SCStops.IsLaw ν (SCB26.jointLaw2 (D6.Grid (plan hd Q ε h) p x) (D7.PS x)
      (D6.hidden x (plan hd Q ε h) p).toV2 τ)) :
    let L₀ := plan hd Q ε h
    let s := D6.readStatus x L₀ p τ
    let rp := D6.auxiliary x w L₀ s
    let J := winLongRows rp n o
    ∑ q, ν q * ∑ i ∈ J, ∑ y ∈ pres i,
        (rowA x.P.GS (bbOf x.P w) L₀.Cm { rp.F with y := fun _ => y } r
            (firstAux hd x w L₀ s start reach) i (ConcreteD.bv q.2) ^ 2 +
          |rowE x.P.GS (bbOf x.P w) x.t L₀.Cm L₀.Cp { rp.F with y := fun _ => y } r i
            (ConcreteD.bv q.2)|) ≤
      C_sh hd * Real.exp (Cg_sh hd * reach) * Real.exp (-(κ_sh hd * r)) *
        (Probe2A5.zWord x.P (D0.path hd ε) w +
          SCProb.kl ν (SCB26.jointLaw2 (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2 τ)) := by
  dsimp only
  let L₀ := plan hd Q ε h
  let s := D6.readStatus x L₀ p τ
  let rp := D6.auxiliary x w L₀ s
  let J := winLongRows rp n o
  let bb := bbOf x.P w
  have hKL := ConcreteEU4.N.kl_lift_jointLaw2 hd
  obtain ⟨νB, hνB, hkl_le, hexp_eq⟩ := hKL.1 (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2 τ ν hν
  have hGS : (D7.PS x).GS = x.P.GS := by
    ext u v
    change (x.P.GS.Adj u v ∧ u ∈ x.P.S ∧ v ∈ x.P.S) ↔ x.P.GS.Adj u v
    exact ⟨fun h => h.1, fun h => ⟨h, h.2.1, h.2.2⟩⟩
  have hS : (D7.PS x).S = x.P.S := rfl
  have hrep := P15.certified_rows hd x ht w hw L₀ s D0.initialCap
  -- `x.P.S`-locality of each term in `f σ`
  let f : (x.V → Bool) → ℝ := fun σ =>
    ∑ i ∈ J, ∑ y ∈ pres i,
      (rowA x.P.GS bb L₀.Cm { rp.F with y := fun _ => y } r
          (firstAux hd x w L₀ s start reach) i σ ^ 2 +
        |rowE x.P.GS bb x.t L₀.Cm L₀.Cp { rp.F with y := fun _ => y } r i σ|)
  have hfloc : ∀ σ, f σ = f (ConcreteD4.restrictS4 (D7.PS x).S σ) := by
    intro σ
    rw [hS]
    refine sum_congr rfl fun i hi => sum_congr rfl fun y hy => ?_
    have hiL : i ∈ rowsL rp := (mem_filter.mp hi).1
    have hrow : RowOK x.P.GS d (bbOf x.P w) x.t 4 (P15.Certs.markC hd) 3 1 rp.F i := hrep.1 i hiL
    have hyS : y ∈ (rp.F.T i).S := (hpres i hi y hy).1
    have hdt_loc : Probe3LEVELS.Dlev (rowS x.P.GS bb { rp.F with y := fun _ => y } r) i σ =
        Probe3LEVELS.Dlev (rowS x.P.GS bb { rp.F with y := fun _ => y } r) i
          (ConcreteD4.restrictS4 x.P.S σ) := by
      unfold Probe3LEVELS.Dlev rowS
      dsimp only [LvRows.apre, LvRows.T, LvRows.y, LvRows.pm]
      rw [SCLevels.chg3_sum, SCLevels.chg3_sum]
      have h1 := hKL.2 x.P w rp.F i hrow y hyS r σ
      have h2 := hKL.2 x.P w rp.F i hrow y hyS (r + 1) σ
      change fcCut x.P.GS d (apreY bb rp.F i y) (treeP (rp.F.T i) y (rp.F.pm i) r) σ -
          fcCut x.P.GS d (apreY bb rp.F i y) (treeP (rp.F.T i) y (rp.F.pm i) (r + 1)) σ = _
      rw [h1, h2]
      rfl
    have hell_loc := firstAux_on_S hd x w L₀ s start reach i σ
    unfold rowA rowE Probe3LEVELS.Aval Probe3LEVELS.Eval
    rw [hdt_loc, hell_loc]
  change ∑ q, ν q * f (ConcreteD.bv q.2) ≤ _
  rw [hexp_eq f hfloc]
  -- Bound `f σ` by the full `((rp.F.T i).S).filter (·.length ≤ reach)` sum
  have hf_le : ∀ σ, f σ ≤ ∑ i ∈ J, ∑ y ∈ ((rp.F.T i).S).filter (fun y => y.length ≤ reach),
      (rowA x.P.GS bb L₀.Cm { rp.F with y := fun _ => y } r
          (firstAux hd x w L₀ s start reach) i σ ^ 2 +
        |rowE x.P.GS bb x.t L₀.Cm L₀.Cp { rp.F with y := fun _ => y } r i σ|) := fun σ =>
    sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.mpr (hpres i hi y hy))
      (fun _ _ _ => add_nonneg (sq_nonneg _) (abs_nonneg _))
  have hmuC_eq : SCCutsPre.muC (D7.PS x).GS d = SCCutsPre.muC x.P.GS d := by
    have hcongr : ∀ (G₁ G₂ : SimpleGraph x.V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
        G₁ = G₂ → SCCutsPre.muC G₁ d = SCCutsPre.muC G₂ d := by
      intro G₁ G₂ _ _ heq; subst heq; congr 1
    exact hcongr _ _ hGS
  have hmu := shifted_n15_all_muC hd hδ x w L₀ s ht hw (Nat.le_add_right _ _) rfl n o reach start r
    hstart hsr νB hνB.1 hνB.2.1 (by rw [← hmuC_eq]; exact hνB.2.2)
  have hZle : zN5 x.P.GS d (bbList bb x.t) ≤ Probe2A5.zWord x.P (D0.path hd ε) w := by
    rw [(ConcreteD.N.bb_backbone_proof x.P w hw).2]
    exact D0.path_N5 hd ε x.V x.P.GS x.P.GS_degree_le (SCGreen.barePath x.P w).reverse
  have hkl_le' : SCProb.kl νB (SCCutsPre.muC x.P.GS d) ≤
      SCProb.kl ν (SCB26.jointLaw2 (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2 τ) := by
    rw [← hmuC_eq]; exact hkl_le
  calc ∑ σ, νB σ * f σ
      ≤ ∑ σ, νB σ * ∑ i ∈ J, ∑ y ∈ ((rp.F.T i).S).filter (fun y => y.length ≤ reach),
          (rowA x.P.GS bb L₀.Cm { rp.F with y := fun _ => y } r
              (firstAux hd x w L₀ s start reach) i σ ^ 2 +
            |rowE x.P.GS bb x.t L₀.Cm L₀.Cp { rp.F with y := fun _ => y } r i σ|) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hf_le σ) (hνB.1 σ)
    _ ≤ C_sh hd * Real.exp (Cg_sh hd * reach) * Real.exp (-(κ_sh hd * r)) *
          (zN5 x.P.GS d (bbList bb x.t) + SCProb.kl νB (SCCutsPre.muC x.P.GS d)) := hmu
    _ ≤ C_sh hd * Real.exp (Cg_sh hd * reach) * Real.exp (-(κ_sh hd * r)) *
          (Probe2A5.zWord x.P (D0.path hd ε) w +
            SCProb.kl ν (SCB26.jointLaw2 (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2 τ)) := by
        have hC := C_sh_nonneg hd
        gcongr

end ShiftedN15Main

end CritFPTAS.CA1V2J.P16.altAgy.ShiftedN15
end
